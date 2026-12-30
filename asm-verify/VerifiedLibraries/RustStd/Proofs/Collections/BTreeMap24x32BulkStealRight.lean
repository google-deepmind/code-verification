/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Atoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs
public import ProofLib.Arm64.ABI.V2

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32BulkStealRightDecomp
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# ProofLib V5 Tier-0 `MidProg` Proof for Rust 1.98.1 `BTreeMap<K, V>` `bulk_steal_right` (`24x32`)

Verifies `BalancingContext<K, V>::bulk_steal_right(&mut self, count)` for the canonical
`(size_of::<K>() = 24, size_of::<V>() = 32, align = 8)` layout (`163` instructions, `256`-byte
stack frame), exporting both layout-only raw-slot machine theorems (`*_raw_*`) and generic
high-level KV-node theorems (`btreeMap24x32_bulk_steal_right_*`) lifted via
`btreeMap24x32BulkStealRight_kv_of_raw`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32BulkStealRightDecomp

/-! ## 1. External Environment & Single-Function `MidProg` Linking -/

private abbrev bsrSymMemcpy : SymId := 0
private abbrev bsrSymMemmove : SymId := 1
private abbrev bsrSymSelf : SymId := 2

private def bsrSymAddr (plCanon : LinkPlacement) : SymId → BitVec 64
  | 0 => plCanon.symAddr btreeSymMemcpy
  | 1 => plCanon.symAddr btreeSymMemmove
  | 2 => plCanon.atomAddr btreeMap24x32BulkStealRightCanonAtom.id
  | _ => 0#64

private def bsrStackOf : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 256
  | _ => 0

private def bsrMemcpyPre (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src .full srcBs
  | _ => ⌜False⌝

private def bsrMemcpyPost (srcBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [] => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs
  | _, _ => ⌜False⌝

private def bsrMemmovePre (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
      let (base, bufBs, dstOff, srcOff) := p
      ⌜dst = base + BitVec.ofNat 64 dstOff ∧ src = base + BitVec.ofNat 64 srcOff ∧
        dstOff + n.toNat ≤ bufBs.length ∧ srcOff + n.toNat ≤ bufBs.length ∧
        n.toNat < 2 ^ 63 ∧ base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
      ptsTo base .full bufBs
  | _ => ⌜False⌝

private def bsrMemmovePost (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, n], [] =>
      let (base, bufBs, dstOff, srcOff) := p
      ptsTo base .full
        (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n.toNat))
  | _, _ => ⌜False⌝

private def bsrExt (plCanon : LinkPlacement) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (bsrSymAddr plCanon) btreeMap24x32BulkStealRight_ccTable).withCallFam
      bsrSymMemcpy 1 (fun srcBs => mkV4GprSpec 1 3 0 (bsrMemcpyPre srcBs) (bsrMemcpyPost srcBs))).withCallFam
      bsrSymMemmove 1 (fun p => mkV4GprSpec 1 3 0 (bsrMemmovePre p) (bsrMemmovePost p))

private theorem bsrExt_memcpy (plCanon : LinkPlacement) (srcBs : List (BitVec 8)) :
    (bsrExt plCanon).calls bsrSymMemcpy 1
      (mkV4GprSpec 1 3 0 (bsrMemcpyPre srcBs) (bsrMemcpyPost srcBs)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ srcBs)

private theorem bsrExt_memmove (plCanon : LinkPlacement)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    (bsrExt plCanon).calls bsrSymMemmove 1
      (mkV4GprSpec 1 3 0 (bsrMemmovePre (base, bufBs, dstOff, srcOff))
        (bsrMemmovePost (base, bufBs, dstOff, srcOff))) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (base, bufBs, dstOff, srcOff)

private def bsrProg : MidProg :=
  MidProg.add MidProg.empty bsrSymSelf
    { fn := btreeMap24x32BulkStealRight_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeMap24x32BulkStealRight_hints.frameSize
        btreeMap24x32BulkStealRight_hints.chunks }

private theorem bsrExtSound {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_addr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hmemcpy_addr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym) :
    Arm64ExtSound onExit ctx (bsrExt plCanon) bsrStackOf .sysv := by
  have hEmpty : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (bsrSymAddr plCanon) btreeMap24x32BulkStealRight_ccTable)
      bsrStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := List (BitVec 8))
    (sym := bsrSymMemcpy) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun srcBs => memcpyUninitSpec .full srcBs)
    (preFn := bsrMemcpyPre) (postFn := bsrMemcpyPost)
    hEmpty (by simp [Arm64EnvCtx.empty]; decide)
    (fun _ => Nat.le_refl 0)
    (fun srcBs rb => by
      simp only [bsrMemcpyPre, aapcs64GprVals, memcpyUninitSpec]
      exact Entails.rfl)
    (fun srcBs rb rb' => by
      simp only [bsrMemcpyPost, aapcs64GprVals, memcpyUninitSpec]
      exact sepConj_mono Entails.rfl (sepConj_elim_left _ _))
    (fun srcBs => by
      simp only [Arm64EnvCtx.empty, bsrSymAddr, hmemcpy_addr]
      exact (memOps.memcpy_uninit_ok .full srcBs).mono_ctx hmem_ctx)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × List (BitVec 8) × Nat × Nat)
    (sym := bsrSymMemmove) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
    (preFn := bsrMemmovePre) (postFn := bsrMemmovePost)
    h1 (by simp [Arm64EnvCtx.empty]; decide)
    (fun _ => Nat.le_refl 0)
    (fun p rb => by
      rcases p with ⟨base, bufBs, dstOff, srcOff⟩
      simp only [bsrMemmovePre, aapcs64GprVals, memmoveInBufSpec]
      exact Entails.rfl)
    (fun p rb rb' => by
      rcases p with ⟨base, bufBs, dstOff, srcOff⟩
      simp only [bsrMemmovePost, aapcs64GprVals, memmoveInBufSpec]
      exact sepConj_elim_left _ _)
    (fun p => by
      simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, bsrSymAddr, hmemmove_addr]
      exact (memOps.memmove_in_buf_ok p.1 p.2.1 p.2.2.1 p.2.2.2).mono_ctx hmem_ctx)

private theorem bsrProgLinked {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hExt : Arm64ExtSound onExit ctx (bsrExt plCanon) bsrStackOf .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32BulkStealRightCanonAtom plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded btreeMap24x32BulkStealRightCanonAtom plCanon) :
    Arm64ProgLinked onExit ctx bsrProg (bsrExt plCanon) bsrStackOf .sysv := by
  have hDescAll : ∀ desc ∈ btreeMap24x32BulkStealRight_hints.callees,
      (desc.sym = 0 ∧ desc.target = .sym btreeSymMemcpy false ∧
        desc.addend = 0 ∧ desc.flavor = .sysv) ∨
      (desc.sym = 1 ∧ desc.target = .sym btreeSymMemmove false ∧
        desc.addend = 0 ∧ desc.flavor = .sysv) := by decide
  refine (arm64ProgLinked_empty hExt).add (cc := btreeMap24x32BulkStealRight_cc)
    (by simp [bsrExt, Arm64EnvCtx.empty]; decide)
    fun envCtx hSym hInd hCc hEnvCalls => ?_
  have hLower := btreeMap24x32BulkStealRight_lowerSoundWith onExit plCanon ctx envCtx 0 (fun _ => 0)
    hCode hVen (fun _ _ => Nat.le_refl 0) fun desc calleeCc sig spec hMem hLook hSig hCall => by
      have hEnvCalls' := fun (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc)
          (sg : CallSig) (sp : V4CallSpec SepProp) (hL : btreeMap24x32BulkStealRight_ccTable.lookup cId = some c)
          (hS : callConvToCallSig? c (bsrStackOf s) .sysv = some sg) (hC : envCtx.calls s cId sp) =>
        hEnvCalls s cId c sg sp (by simpa [bsrExt, Arm64EnvCtx.empty] using hL) hS hC
      rcases hDescAll desc hMem with ⟨hS, hT, hA, hF⟩ | ⟨hS, hT, hA, hF⟩
      · rw [hT, hA]
        rw [hF] at hSig
        rw [hS] at hCall
        refine ⟨rfl, ?_⟩
        simpa [bsrExt, Arm64EnvCtx.empty, bsrSymAddr, LinkPlacement.resolveTarget_sym_zero] using
          hEnvCalls' 0 desc.ccId calleeCc sig spec hLook hSig hCall
      · rw [hT, hA]
        rw [hF] at hSig
        rw [hS] at hCall
        refine ⟨rfl, ?_⟩
        simpa [bsrExt, Arm64EnvCtx.empty, bsrSymAddr, LinkPlacement.resolveTarget_sym_zero] using
          hEnvCalls' 1 desc.ccId calleeCc sig spec hLook hSig hCall
  have hFs : btreeMap24x32BulkStealRight_hints.frameSize + 0 = 256 := by decide
  rw [hFs] at hLower
  simpa [bsrExt, Arm64EnvCtx.empty, bsrSymAddr, bsrStackOf] using hLower

/-! ## 2. Pure & Separation-Logic Slice / Header Helpers -/

private theorem bv16_zext64_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem bv64_trunc16_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem ptsTo_flatten_split3 {base : BitVec 64} {stride c : Nat}
    {xs : List (List (BitVec 8))}
    (hAll : AllLen stride xs) (h1 : 1 ≤ c) (h2 : c ≤ xs.length)
    (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take (c - 1)).flatten ∗
       ptsTo (base + BitVec.ofNat 64 (stride * (c - 1))) .full (xs.getD (c - 1) []) ∗
       ptsTo (base + BitVec.ofNat 64 (stride * c)) .full (xs.drop c).flatten) := by
  have hElt : xs.getD (c - 1) [] = xs[c - 1]'(by omega) := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : c - 1 < xs.length)]
  have hDecomp : xs = xs.take (c - 1) ++ [xs[c - 1]'(by omega)] ++ xs.drop c := by
    have hA : xs.take (c - 1) ++ [xs[c - 1]'(by omega)] = xs.take c := by
      have hcEq : c = (c - 1) + 1 := by omega
      rw [← List.take_succ_eq_append_getElem (by omega : c - 1 < xs.length), ← hcEq]
    rw [hA, List.take_append_drop]
  have hFlat : xs.flatten =
      (xs.take (c - 1)).flatten ++ (xs[c - 1]'(by omega) ++ (xs.drop c).flatten) := by
    have h1' := congrArg List.flatten hDecomp
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc] at h1'
    exact h1'
  have hLen1 : (xs.take (c - 1)).flatten.length = stride * (c - 1) := by
    rw [allLen_flatten_length (allLen_take hAll _), List.length_take_of_le (by omega)]
  have hLen2 : (xs[c - 1]'(by omega)).length = stride := allLen_getElem hAll (by omega)
  have hLen3 : (xs.drop c).flatten.length = stride * (xs.length - c) := by
    rw [allLen_flatten_length (allLen_drop hAll _), List.length_drop]
  have hSum : stride * (c - 1) + stride = stride * c := by
    have hcEq : (c - 1) + 1 = c := by omega
    calc stride * (c - 1) + stride = stride * ((c - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = stride * c := by rw [hcEq]
  have hSumTot : stride * c + stride * (xs.length - c) = stride * xs.length := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h2]
  have hB1 : (xs.take (c - 1)).flatten.length + (xs[c - 1]'(by omega) ++ (xs.drop c).flatten).length ≤ 2 ^ 64 := by
    rw [List.length_append, hLen1, hLen2, hLen3]; omega
  have hB2 : (xs[c - 1]'(by omega)).length + (xs.drop c).flatten.length ≤ 2 ^ 64 := by
    rw [hLen2, hLen3]; omega
  rw [hElt, hFlat, ptsTo_append hB1, ptsTo_append hB2, hLen1, hLen2,
      BitVec.add_assoc, ← BitVec.ofNat_add, hSum]

private theorem ptsTo_flatten_join_bsr {base : BitVec 64} {stride c : Nat}
    {ls rs : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hL : AllLen stride ls) (hR : AllLen stride rs) (hSep : sep.length = stride)
    (h64 : stride * (ls.length + c) ≤ 2 ^ 64) (h1 : 1 ≤ c) :
    (ptsTo base .full ls.flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * ls.length)) .full sep ∗
     ptsTo (base + BitVec.ofNat 64 (stride * (ls.length + 1))) .full (rs.take (c - 1)).flatten) =
      ptsTo base .full (bsrNewLeft ls sep rs c).flatten := by
  have hLenL : ls.flatten.length = stride * ls.length := allLen_flatten_length hL
  have hLenR : (rs.take (c - 1)).flatten.length ≤ stride * (c - 1) := by
    rw [allLen_flatten_length (allLen_take hR _)]
    exact Nat.mul_le_mul_left stride (List.length_take_le _ _)
  have hMul : stride * ls.length + stride + stride * (c - 1) = stride * (ls.length + c) := by
    have : ls.length + 1 + (c - 1) = ls.length + c := by omega
    calc stride * ls.length + stride + stride * (c - 1)
        = stride * (ls.length + 1) + stride * (c - 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = stride * (ls.length + 1 + (c - 1)) := by rw [← Nat.mul_add]
      _ = stride * (ls.length + c) := by rw [this]
  have hFlat : (bsrNewLeft ls sep rs c).flatten =
      ls.flatten ++ (sep ++ (rs.take (c - 1)).flatten) := by
    simp [bsrNewLeft, List.flatten_append, List.flatten_cons]
  have hB1 : ls.flatten.length + (sep ++ (rs.take (c - 1)).flatten).length ≤ 2 ^ 64 := by
    rw [List.length_append, hLenL, hSep]; omega
  have hB2 : sep.length + (rs.take (c - 1)).flatten.length ≤ 2 ^ 64 := by
    rw [hSep]; omega
  rw [hFlat, ptsTo_append hB1, ptsTo_append hB2, hLenL, hSep,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem ptsToUninit_split3 (base : BitVec 64) (a b c : Nat) (h64 : a + b + c ≤ 2 ^ 64) :
    ptsToUninit base (a + b + c) =
      (ptsToUninit base a ∗
       ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) c) := by
  rw [show a + b + c = a + (b + c) by omega,
      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_raw_memmove_repack {base : BitVec 64} {stride c : Nat}
    {rs : List (List (BitVec 8))}
    (hAll : AllLen stride rs) (hc : c ≤ rs.length) (h64 : stride * rs.length ≤ 2 ^ 64) :
    ptsTo base .full
      (AtomSep.Pure.writeSlice rs.flatten 0
        (AtomSep.Pure.readSlice rs.flatten (stride * c) (stride * (rs.length - c)))) ⊢
      |==> (ptsTo base .full (bsrNewRight rs c).flatten ∗
            ptsToUninit (base + BitVec.ofNat 64 (stride * (rs.length - c))) (stride * c)) := by
  have hRead : AtomSep.Pure.readSlice rs.flatten (stride * c) (stride * (rs.length - c)) =
      (rs.drop c).flatten := by
    rw [allLen_readSlice hAll c (rs.length - c)]
    rw [List.take_of_length_le (by simp)]
  have hWrite : AtomSep.Pure.writeSlice rs.flatten 0 (rs.drop c).flatten =
      (rs.drop c ++ rs.drop (rs.length - c)).flatten := by
    have h0 : (0 : Nat) = stride * 0 := by omega
    rw [h0, allLen_writeSlice hAll (allLen_drop hAll c) 0]
    simp [List.length_drop]
  rw [hRead, hWrite]
  have hAll2 : AllLen stride (rs.drop c ++ rs.drop (rs.length - c)) :=
    allLen_append.mpr ⟨allLen_drop hAll c, allLen_drop hAll (rs.length - c)⟩
  have hLen2 : (rs.drop c ++ rs.drop (rs.length - c)).length = rs.length := by
    simp
  have hRepack := ptsTo_uninit_repack (base := base) (stride := stride)
    (cap := rs.length) (len := rs.length - c) hAll2 hLen2 (by omega) h64
  have hTake : (rs.drop c ++ rs.drop (rs.length - c)).take (rs.length - c) = bsrNewRight rs c := by
    simp [bsrNewRight]
  have hSub : rs.length - (rs.length - c) = c := by omega
  rw [hTake, hSub] at hRepack
  exact hRepack

private theorem ptsTo_edges_split2 {base : BitVec 64} {c : Nat} {es : List (BitVec 64)}
    (hc : c ≤ es.length) (h64 : 8 * es.length ≤ 2 ^ 64) :
    ptsTo base .full (es.map AsmCore.leBytes64).flatten =
      (ptsTo base .full ((es.take c).map AsmCore.leBytes64).flatten ∗
       ptsTo (base + BitVec.ofNat 64 (8 * c)) .full ((es.drop c).map AsmCore.leBytes64).flatten) := by
  have hFlat : (es.map AsmCore.leBytes64).flatten =
      ((es.take c).map AsmCore.leBytes64).flatten ++ ((es.drop c).map AsmCore.leBytes64).flatten := by
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hLen1 : ((es.take c).map AsmCore.leBytes64).flatten.length = 8 * c := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_take_of_le hc]
  have hLen2 : ((es.drop c).map AsmCore.leBytes64).flatten.length = 8 * (es.length - c) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_drop]
  rw [hFlat, ptsTo_append (by omega), hLen1]

private theorem ptsTo_edges_join {base : BitVec 64} {c : Nat} {le re : List (BitVec 64)}
    (h64 : 8 * (le.length + c) ≤ 2 ^ 64) :
    (ptsTo base .full (le.map AsmCore.leBytes64).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (8 * le.length)) .full ((re.take c).map AsmCore.leBytes64).flatten) =
      ptsTo base .full ((bsrNewLeftEdges le re c).map AsmCore.leBytes64).flatten := by
  have hLen1 : (le.map AsmCore.leBytes64).flatten.length = 8 * le.length := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map]
  have hLen2 : ((re.take c).map AsmCore.leBytes64).flatten.length ≤ 8 * c := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map]
    exact Nat.mul_le_mul_left 8 (List.length_take_le _ _)
  simp only [bsrNewLeftEdges, List.map_append, List.flatten_append]
  rw [ptsTo_append (by omega), hLen1]

private theorem ptsTo_edges_memmove_repack {base : BitVec 64} {c : Nat} {re : List (BitVec 64)}
    (hc : c ≤ re.length) (h64 : 8 * re.length ≤ 2 ^ 64) :
    ptsTo base .full
      (AtomSep.Pure.writeSlice (re.map AsmCore.leBytes64).flatten 0
        (AtomSep.Pure.readSlice (re.map AsmCore.leBytes64).flatten (8 * c)
          (8 * (re.length - c)))) ⊢
      |==> (ptsTo base .full ((bsrNewRightEdges re c).map AsmCore.leBytes64).flatten ∗
            ptsToUninit (base + BitVec.ofNat 64 (8 * (re.length - c))) (8 * c)) := by
  have hAll := allLen_map_leBytes64 re
  have hRead : AtomSep.Pure.readSlice (re.map AsmCore.leBytes64).flatten (8 * c)
      (8 * (re.length - c)) = ((re.drop c).map AsmCore.leBytes64).flatten := by
    rw [allLen_readSlice hAll c (re.length - c), ← List.map_drop, ← List.map_take]
    rw [List.take_of_length_le (by simp)]
  have hWrite : AtomSep.Pure.writeSlice (re.map AsmCore.leBytes64).flatten 0
      ((re.drop c).map AsmCore.leBytes64).flatten =
      ((re.drop c ++ re.drop (re.length - c)).map AsmCore.leBytes64).flatten := by
    have h0 : (0 : Nat) = 8 * 0 := by omega
    rw [h0, allLen_writeSlice hAll (allLen_map_leBytes64 _) 0]
    simp [List.length_drop, List.map_append, List.map_drop]
  rw [hRead, hWrite]
  have hLen2 : (re.drop c ++ re.drop (re.length - c)).length = re.length := by
    simp
  have hRepack := ptsTo_uninit_repack_edges (base := base) (cap := re.length)
    (liveLen := re.length - c) hLen2 (by omega) h64
  have hTake : (re.drop c ++ re.drop (re.length - c)).take (re.length - c) =
      bsrNewRightEdges re c := by
    simp [bsrNewRightEdges]
  have hSub : re.length - (re.length - c) = c := by omega
  rw [hTake, hSub] at hRepack
  exact hRepack

private theorem ptsTo_edges_split_at_elem {base : BitVec 64} {es : List (BitVec 64)}
    {i : Nat} (hi : i < es.length) (h64 : 8 * es.length ≤ 2 ^ 64) :
    ptsTo base .full (es.map AsmCore.leBytes64).flatten =
      (ptsTo base .full ((es.take i).map AsmCore.leBytes64).flatten ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (es[i]'hi) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full
         ((es.drop (i + 1)).map AsmCore.leBytes64).flatten) := by
  have hDecomp : es = es.take i ++ [es[i]'hi] ++ es.drop (i + 1) := by
    rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
  have hFlat : (es.map AsmCore.leBytes64).flatten =
      ((es.take i).map AsmCore.leBytes64).flatten ++
      (AsmCore.leBytes64 (es[i]'hi) ++ ((es.drop (i + 1)).map AsmCore.leBytes64).flatten) := by
    have h1' := congrArg (fun l => (l.map AsmCore.leBytes64).flatten) hDecomp
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at h1'
    exact h1'
  have hLen1 : ((es.take i).map AsmCore.leBytes64).flatten.length = 8 * i := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map,
        List.length_take_of_le (by omega)]
  have hLen2 : (AsmCore.leBytes64 (es[i]'hi)).length = 8 := by simp
  have hLen3 : ((es.drop (i + 1)).map AsmCore.leBytes64).flatten.length = 8 * (es.length - (i + 1)) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_drop]
  have hB1 : ((es.take i).map AsmCore.leBytes64).flatten.length +
      (AsmCore.leBytes64 (es[i]'hi) ++ ((es.drop (i + 1)).map AsmCore.leBytes64).flatten).length ≤ 2 ^ 64 := by
    rw [List.length_append, hLen1, hLen2, hLen3]; omega
  have hB2 : (AsmCore.leBytes64 (es[i]'hi)).length +
      ((es.drop (i + 1)).map AsmCore.leBytes64).flatten.length ≤ 2 ^ 64 := by
    rw [hLen2, hLen3]; omega
  rw [hFlat, ptsTo_append hB1, ptsTo_append hB2, hLen1, hLen2,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSum : 8 * i + 8 = 8 * (i + 1) := by omega
  rw [hSum]; rfl

/-! ## 3. Counted Loop (`blk 11`) & Post-Steal Tail (`blk 10`) -/

private theorem bsr_loop11_wp {onExit : ProcessOutcome → Prop} (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (rightPtr : BitVec 64) (remEdges : List (BitVec 64))
    (count : Nat) (hLen : 1 ≤ remEdges.length) (hLe : remEdges.length ≤ BTREE_MAX_EDGES)
    (post tailPost : List Val → SepProp) (F : SepProp)
    (hDone : (ptsTo (rightPtr + 0x278#64) .full (remEdges.map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 remEdges ∗ F) ⊢ post []) :
    (ptsTo (rightPtr + 0x278#64) .full (remEdges.map AsmCore.leBytes64).flatten ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr count remEdges ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 11
        [.int .w64 (BitVec.ofNat 64 remEdges.length), .int .w64 rightPtr, .int .w64 0#64] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ (i : Nat),
      ⌜rem = remEdges.length - i ∧ i < remEdges.length ∧
        args = [.int .w64 (BitVec.ofNat 64 remEdges.length),
                .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 i)]⌝ ∗
      ptsTo (rightPtr + 0x278#64) .full (remEdges.map AsmCore.leBytes64).flatten ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (remEdges.take i) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr (count + i) (remEdges.drop i) ∗ F
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := bsrExt plCanon) (cfg := cfg)
    (fn := btreeMap24x32BulkStealRight_l2) (ab := ab) (post := post) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) 11 inv fun n args ih => by
      refine sepExists_elim fun i => ?_
      refine pure_sepConj_elim_left fun ⟨hRem, hi, hArgs⟩ => ?_
      subst hArgs
      have hDropEq : remEdges.drop i = (remEdges[i]'hi) :: remEdges.drop (i + 1) :=
        List.drop_eq_getElem_cons hi
      have hLe12 : remEdges.length ≤ 12 := hLe
      have hSplitEdge := ptsTo_edges_split_at_elem (base := rightPtr + 0x278#64) hi (by omega)
      rw [hDropEq, BTreeParentHdrsAt_cons, hSplitEdge]
      unfold BTreeParentHdrAt BTreeParentIdxAt
      simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      prog_enter
      prog_pure_n 7
      have hEdgeAddr :
          rightPtr + (BitVec.ofNat 64 i <<< 3) + 0x278#64 =
            rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * i) := by
        have hShl : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          omega
        rw [hShl]; bv_omega
      rw [hEdgeAddr]
      prog_steps_block
      have hTrunc : (BitVec.ofNat 64 i).truncate 16 = BitVec.ofNat 16 i := bv64_trunc16_ofNat i
      rw [hTrunc]
      have hTakeNext : remEdges.take (i + 1) = remEdges.take i ++ [remEdges[i]'hi] :=
        List.take_succ_eq_append_getElem hi
      have hRejoinHdr :
          (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (remEdges.take i) ∗
           ptsToU64 (remEdges[i]'hi + 0x160#64) .full rightPtr ∗
           ptsToU16 (remEdges[i]'hi + 0x270#64) .full (BitVec.ofNat 16 i)) =
            BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (remEdges.take (i + 1)) := by
        rw [hTakeNext, BTreeParentHdrsAt_append, List.length_take_of_le (by omega),
            Nat.zero_add, BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp]
        unfold BTreeParentHdrAt BTreeParentIdxAt
        simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      by_cases hNext : i + 1 < remEdges.length
      · have hCond : (BitVec.ofNat 64 remEdges.length != BitVec.ofNat 64 i + 1#64) = true := by
          rw [hAdd1]; simp only [bne_iff_ne, ne_eq]
          intro hEq
          have hToNat := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat] at hToNat
          have h1 : remEdges.length < 2 ^ 64 := by omega
          have h2 : i + 1 < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hToNat
          omega
        prog_branch_true by exact hCond
        rw [hAdd1]
        refine Entails.trans ?_ (ih (remEdges.length - (i + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine pure_sepConj_intro_left ⟨rfl, hNext, rfl⟩ ?_
        have hRejoinEdge := hSplitEdge.symm
        have hU64 : ptsTo (remEdges[i]'hi + 0x160#64) .full
            (Val.encodeLE MemW.w64 (Val.int W.w64 rightPtr)) =
            ptsToU64 (remEdges[i]'hi + 0x160#64) .full rightPtr := rfl
        have hU16 : ptsTo (remEdges[i]'hi + 0x270#64) .full
            (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 i))) =
            ptsToU16 (remEdges[i]'hi + 0x270#64) .full (BitVec.ofNat 16 i) := rfl
        rw [hU64, hU16, ← hRejoinHdr, hRejoinEdge, show count + i + 1 = count + (i + 1) by omega]
        sep_perm
      · have hEnd : i + 1 = remEdges.length := by omega
        have hCond : (BitVec.ofNat 64 remEdges.length != BitVec.ofNat 64 i + 1#64) = false := by
          rw [hAdd1, hEnd]; simp
        prog_branch_false by exact hCond
        prog_steps
        have hRejoinEdge := hSplitEdge.symm
        have hDropNil : remEdges.drop (i + 1) = [] := by rw [hEnd, List.drop_length]
        have hTakeAll : remEdges.take (i + 1) = remEdges := by rw [hEnd, List.take_length]
        have hU64 : ptsTo (remEdges[i]'hi + 0x160#64) .full
            (Val.encodeLE MemW.w64 (Val.int W.w64 rightPtr)) =
            ptsToU64 (remEdges[i]'hi + 0x160#64) .full rightPtr := rfl
        have hU16 : ptsTo (remEdges[i]'hi + 0x270#64) .full
            (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 i))) =
            ptsToU16 (remEdges[i]'hi + 0x270#64) .full (BitVec.ofNat 16 i) := rfl
        refine Entails.trans ?_ hDone
        rw [hU64, hU16, hRejoinEdge, hDropNil, BTreeParentHdrsAt_nil]
        rw [show BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 remEdges =
              BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (remEdges.take (i + 1)) from by rw [hTakeAll],
            ← hRejoinHdr]
        sep_perm
  refine Entails.trans ?_ (hLoop remEdges.length _)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine pure_sepConj_intro_left ⟨by omega, by omega, rfl⟩ ?_
  simp only [List.take_zero, List.drop_zero, BTreeParentHdrsAt_nil, Nat.add_zero]
  sep_perm

private theorem bsr_blk10_wp {onExit : ProcessOutcome → Prop} (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (rightPtr : BitVec 64) (rLen count : Nat) (rEdges : List (BitVec 64))
    (hc : count ≤ rLen) (hrLe : rLen ≤ BTREE_CAPACITY) (hrE : rEdges.length = rLen + 1)
    (post tailPost : List Val → SepProp) (F : SepProp)
    (hDone : (ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.drop count) ∗ F) ⊢ post []) :
    (ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr count (rEdges.drop count) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 10
        [.int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (rLen - count))] := by
  prog_enter
  prog_steps_block
  have hRemLen : (rEdges.drop count).length = rLen - count + 1 := by simp [hrE]; omega
  have hRemEq : BitVec.ofNat 64 (rLen - count) + 1#64 =
      BitVec.ofNat 64 (rEdges.drop count).length := by
    rw [hRemLen]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [hRemEq]
  exact bsr_loop11_wp plCanon cfg ab rightPtr (rEdges.drop count) count
    (by omega) (by change rLen ≤ 11 at hrLe; change (rEdges.drop count).length ≤ 12; omega)
    post tailPost F hDone

/-! ## 4. Framed `blk 2` Lemma (Inline Separator Swap + 4 `memcpy`/`memmove` Calls) -/

private theorem bsr_stack160_reclaim (p : BitVec 64)
    (rvLo rvHi skLo svLo svHi : BitVec 128) (skHi : BitVec 64) :
    (ptsToU128 p .full rvLo ∗ ptsToU128 (p + 16#64) .full rvHi ∗
     ptsToU128 (p + 32#64) .full skLo ∗ ptsToU64 (p + 48#64) .full skHi ∗
     ptsToU128 (p + 56#64) .full svLo ∗ ptsToU128 (p + 72#64) .full svHi ∗
     ptsToUninit (p + 88#64) 8 ∗ ptsToU128 (p + 96#64) .full skLo ∗
     ptsToU64 (p + 112#64) .full skHi ∗ ptsToUninit (p + 120#64) 8 ∗
     ptsToU128 (p + 128#64) .full svLo ∗ ptsToU128 (p + 144#64) .full svHi) ⊢
    |==> ptsToUninit p 160 := by
  refine Entails.trans (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (ptsToU64_to_uninit _ _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (bupd_intro _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _)
    (bupd_sep_pair (ptsToU64_to_uninit _ _)
    (bupd_sep_pair (bupd_intro _)
    (bupd_sep_pair (ptsToU128_to_uninit _ _) (ptsToU128_to_uninit _ _)))))))))))) ?_
  refine bupd_mono ?_
  have hUn : ptsToUninit p 160 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗
       ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 16 ∗
       ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 8 ∗
       ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16) := by
    rw [← ptsToUninit_split_at p 128 16 16 (by omega),
        ← ptsToUninit_split_at p 120 8 32 (by omega),
        ← ptsToUninit_split_at p 112 8 40 (by omega),
        ← ptsToUninit_split_at p 96 16 48 (by omega),
        ← ptsToUninit_split_at p 88 8 64 (by omega),
        ← ptsToUninit_split_at p 72 16 72 (by omega),
        ← ptsToUninit_split_at p 56 16 88 (by omega),
        ← ptsToUninit_split_at p 48 8 104 (by omega),
        ← ptsToUninit_split_at p 32 16 112 (by omega),
        ← ptsToUninit_split_at p 16 16 128 (by omega),
        ← ptsToUninit_split p 16 144 (by omega)]
  rw [hUn]; exact Entails.rfl

private theorem bsr_blk2_repack (leftPtr rightPtr : BitVec 64) (count : Nat)
    (sepK sepV : List (BitVec 8)) (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hC1 : 1 ≤ count) (hCr : count ≤ rKeys.length)
    (hLCap : lKeys.length + count ≤ 11) (hRCap : rKeys.length ≤ 11)
    (hSepKLen : sepK.length = 24) (hSepVLen : sepV.length = 32)
    (hLKAll : AllLen 24 lKeys) (hLVLen : lVals.length = lKeys.length) (hLVAll : AllLen 32 lVals)
    (hRKAll : AllLen 24 rKeys) (hRVLen : rVals.length = rKeys.length) (hRVAll : AllLen 32 rVals) :
    (ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full sepK ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + BitVec.ofNat 64 (24 + 24 * (count - 1)))
       (24 * (11 - (lKeys.length + count))) ∗
     ptsTo leftPtr .full lVals.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full sepV ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) .full (rVals.take (count - 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + BitVec.ofNat 64 (32 + 32 * (count - 1)))
       (32 * (11 - (lKeys.length + count))) ∗
     ptsTo (rightPtr + 0x168#64) .full
       (AtomSep.Pure.writeSlice rKeys.flatten 0
         (AtomSep.Pure.readSlice rKeys.flatten (24 * count)
           (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
     ptsTo rightPtr .full
       (AtomSep.Pure.writeSlice rVals.flatten 0
         (AtomSep.Pure.readSlice rVals.flatten (32 * count)
           (BitVec.ofNat 64 (32 * (rKeys.length - count))).toNat)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length))) ⊢
    |==> (ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
            (24 * (11 - (lKeys.length + count))) ∗
          ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
            (32 * (11 - (lKeys.length + count))) ∗
          ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
            (24 * (11 - (rKeys.length - count))) ∗
          ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
            (32 * (11 - (rKeys.length - count)))) := by
  have hRepK := ptsTo_raw_memmove_repack (base := rightPtr + 0x168#64) (stride := 24) (c := count)
    hRKAll hCr (by omega)
  have hRepV := ptsTo_raw_memmove_repack (base := rightPtr) (stride := 32) (c := count)
    hRVAll (by omega) (by omega)
  have hRepV' : ptsTo rightPtr .full
      (AtomSep.Pure.writeSlice rVals.flatten 0
        (AtomSep.Pure.readSlice rVals.flatten (32 * count)
          (BitVec.ofNat 64 (32 * (rKeys.length - count))).toNat)) ⊢
      |==> (ptsTo rightPtr .full (bsrNewRight rVals count).flatten ∗
            ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count))) (32 * count)) := by
    have hToNat : (BitVec.ofNat 64 (32 * (rKeys.length - count))).toNat = 32 * (rVals.length - count) := by
      simp [BitVec.toNat_ofNat, hRVLen]; omega
    rw [hToNat]; simpa [hRVLen] using hRepV
  have hRepK' : ptsTo (rightPtr + 0x168#64) .full
      (AtomSep.Pure.writeSlice rKeys.flatten 0
        (AtomSep.Pure.readSlice rKeys.flatten (24 * count)
          (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat)) ⊢
      |==> (ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
            ptsToUninit (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (rKeys.length - count))) (24 * count)) := by
    have hToNat : (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat = 24 * (rKeys.length - count) := by
      simp [BitVec.toNat_ofNat]; omega
    rw [hToNat]; exact hRepK
  have hJoinLK := ptsTo_flatten_join_bsr (base := leftPtr + 0x168#64) (stride := 24) (c := count)
    hLKAll hRKAll hSepKLen (by omega) hC1
  have hJoinLV := ptsTo_flatten_join_bsr (base := leftPtr) (stride := 32) (c := count)
    hLVAll hRVAll hSepVLen (by omega) hC1
  have hJoinRKU : (ptsToUninit (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (rKeys.length - count))) (24 * count) ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length))) =
      ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
        (24 * (11 - (rKeys.length - count))) := by
    have hSum : 24 * (11 - (rKeys.length - count)) = 24 * count + 24 * (11 - rKeys.length) := by omega
    rw [hSum, ptsToUninit_add (by omega)]
    have hA1 : rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (rKeys.length - count)) =
        rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA2 : rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)) + BitVec.ofNat 64 (24 * count) =
        rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [hA1, hA2]
  have hJoinRVU : (ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count))) (32 * count) ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length))) =
      ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
        (32 * (11 - (rKeys.length - count))) := by
    have hSum : 32 * (11 - (rKeys.length - count)) = 32 * count + 32 * (11 - rKeys.length) := by omega
    rw [hSum, ptsToUninit_add (by omega)]
    have hA2 : rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)) + BitVec.ofNat 64 (32 * count) =
        rightPtr + BitVec.ofNat 64 (32 * rKeys.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (rightPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [hA2]
  have hLKUAddr : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) +
      BitVec.ofNat 64 (24 + 24 * (count - 1)) =
      leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hLVUAddr : leftPtr + BitVec.ofNat 64 (32 * lKeys.length) +
      BitVec.ofNat 64 (32 + 32 * (count - 1)) =
      leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hLKJoin1 : leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * lKeys.length) =
      leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hLKJoin2 : leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length + 1)) =
      leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); rfl
  have hLVJoin2 : leftPtr + BitVec.ofNat 64 (32 * (lVals.length + 1)) =
      leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64 := by
    rw [hLVLen, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (rightPtr + 0x168#64) .full
        (AtomSep.Pure.writeSlice rKeys.flatten 0
          (AtomSep.Pure.readSlice rKeys.flatten (24 * count)
            (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat)) ∗
     ptsTo rightPtr .full
        (AtomSep.Pure.writeSlice rVals.flatten 0
          (AtomSep.Pure.readSlice rVals.flatten (32 * count)
            (BitVec.ofNat 64 (32 * (rKeys.length - count))).toNat))) ∗ _) ?_
  refine Entails.trans (bupd_sep_pair (bupd_sep_pair hRepK' hRepV') (bupd_intro _)) ?_
  refine bupd_mono ?_
  simp only [BitVec.add_zero]
  rw [← hJoinLK, ← hJoinLV, ← hJoinRKU, ← hJoinRVU, hLKUAddr, hLVUAddr, hLKJoin1, hLKJoin2,
      hLVJoin2, hLVLen]
  sep_perm

private theorem bsr_blk2_wp {onExit : ProcessOutcome → Prop} (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (ctxPtr parentPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx childH count : Nat)
    (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hC1 : 1 ≤ count) (hCr : count ≤ rKeys.length)
    (hLCap : lKeys.length + count ≤ 11) (hRCap : rKeys.length ≤ 11)
    (hIdxLt : leftEdgeIdx < 11) (hSepKLen : sepK.length = 24) (hSepVLen : sepV.length = 32)
    (hLLeaf : leftPtr.toNat + 632 ≤ 2 ^ 64) (hRLeaf : rightPtr.toNat + 632 ≤ 2 ^ 64)
    (hLKAll : AllLen 24 lKeys) (hLVLen : lVals.length = lKeys.length) (hLVAll : AllLen 32 lVals)
    (hRKAll : AllLen 24 rKeys) (hRVLen : rVals.length = rKeys.length) (hRVAll : AllLen 32 rVals)
    (post tailPost : List Val → SepProp) (F : SepProp)
    (hCont :
      (ptsToU64 ctxPtr .full parentPtr ∗
       ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
       ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
       ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) ∗
       ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
         (24 * (11 - (lKeys.length + count))) ∗
       ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
         (32 * (11 - (lKeys.length + count))) ∗
       ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
       ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
         (24 * (11 - (rKeys.length - count))) ∗
       ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
         (32 * (11 - (rKeys.length - count))) ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
       ptsToUninit (ab 0) 160 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 3
        [.int .w64 (BitVec.ofNat 64 childH), .int .w64 leftPtr,
         .int .w64 (BitVec.ofNat 64 lKeys.length), .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 (rKeys.length - count)),
         .int .w64 (BitVec.ofNat 64 childH), .int .w64 (BitVec.ofNat 64 (lKeys.length + 1))]) :
    (ptsToU64 ctxPtr .full parentPtr ∗
     ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
     ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full sepK ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full sepV ∗
     ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) (24 * (11 - lKeys.length)) ∗
     ptsTo (leftPtr + 0#64) .full lVals.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) (32 * (11 - lKeys.length)) ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
     ptsTo (rightPtr + 0#64) .full rVals.flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
     ptsToUninit (ab 0) 160 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 2
        [.int .w64 (BitVec.ofNat 64 (lKeys.length + count)), .int .w64 leftPtr,
         .int .w64 (BitVec.ofNat 64 lKeys.length), .int .w64 (ab 0 + 160#64),
         .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 count),
         .int .w64 ctxPtr, .int .w64 (BitVec.ofNat 64 (rKeys.length - count))] := by
  have hRKGetLen : (rKeys.getD (count - 1) []).length = 24 := by
    simp only [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rKeys.length),
      Option.getD_some]
    exact allLen_getElem hRKAll (by omega)
  have hRVGetLen : (rVals.getD (count - 1) []).length = 32 := by
    simp only [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rVals.length),
      Option.getD_some]
    exact allLen_getElem hRVAll (by omega)
  have hSplitRK := ptsTo_flatten_split3 (base := rightPtr + 0x168#64) (stride := 24)
    (c := count) hRKAll hC1 hCr (by omega)
  have hSplitRV := ptsTo_flatten_split3 (base := rightPtr + 0#64) (stride := 32)
    (c := count) hRVAll hC1 (by omega) (by omega)
  have hLKU : 24 * (11 - lKeys.length) =
      24 + 24 * (count - 1) + 24 * (11 - (lKeys.length + count)) := by omega
  have hLVU : 32 * (11 - lKeys.length) =
      32 + 32 * (count - 1) + 32 * (11 - (lKeys.length + count)) := by omega
  -- Abstract the 8 SIMD/u64 words so `prog_steps` never unfolds `word128OfBytesLE`/`List.getD`
  generalize hskLo : AsmCore.word128OfBytesLE sepK 0 = skLo
  generalize hskHi : AsmCore.word64OfBytesLE sepK 16 = skHi
  generalize hsvLo : AsmCore.word128OfBytesLE sepV 0 = svLo
  generalize hsvHi : AsmCore.word128OfBytesLE sepV 16 = svHi
  generalize hrkLo : AsmCore.word128OfBytesLE (rKeys.getD (count - 1) []) 0 = rkLo
  generalize hrkHi : AsmCore.word64OfBytesLE (rKeys.getD (count - 1) []) 16 = rkHi
  generalize hrvLo : AsmCore.word128OfBytesLE (rVals.getD (count - 1) []) 0 = rvLo
  generalize hrvHi : AsmCore.word128OfBytesLE (rVals.getD (count - 1) []) 16 = rvHi
  rw [hSplitRK, hSplitRV,
      ptsTo_24_split_v128_u64 hRKGetLen, ptsTo_32_split_v128_v128 hRVGetLen,
      ptsTo_24_split_v128_u64 hSepKLen, ptsTo_32_split_v128_v128 hSepVLen,
      hskLo, hskHi, hsvLo, hsvHi, hrkLo, hrkHi, hrvLo, hrvHi]
  rw [show ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (11 - lKeys.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 24 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64)
         (24 * (count - 1)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) +
         BitVec.ofNat 64 (24 + 24 * (count - 1)))
         (24 * (11 - (lKeys.length + count)))) from by
        rw [hLKU]; exact ptsToUninit_split3 _ 24 _ _ (by omega),
      ptsToUninit_24_split_v128_u64]
  rw [show ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (11 - lKeys.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 32 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64)
         (32 * (count - 1)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) +
         BitVec.ofNat 64 (32 + 32 * (count - 1)))
         (32 * (11 - (lKeys.length + count)))) from by
        rw [hLVU]; exact ptsToUninit_split3 _ 32 _ _ (by omega),
      ptsToUninit_32_split_v128_v128]
  -- Split `ab 0` into the 12 stack slices and hide all swap-untouched atoms in opaque `F0`
  prog_alloca_split (ab 0) into [16, 16, 16, 8, 16, 16, 8, 16, 8, 8, 16, 16]
  simp only [BitVec.add_zero]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ctxPtr .full parentPtr ∗
         ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
         ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
         ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
         ptsToU128 (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full skLo ∗
         ptsToU64 (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 16#64) .full skHi ∗
         ptsToU128 (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full svLo ∗
         ptsToU128 (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) + 16#64) .full svHi ∗
         ptsToU128 (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full rkLo ∗
         ptsToU64 (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1)) + 16#64) .full rkHi ∗
         ptsToU128 (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full rvLo ∗
         ptsToU128 (rightPtr + BitVec.ofNat 64 (32 * (count - 1)) + 16#64) .full rvHi ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 16 ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) 8 ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
         ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
         ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
         ptsToUninit (ab 0 + 56#64) 16 ∗ ptsToUninit (ab 0 + 72#64) 16 ∗
         ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 8 ∗
         ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
         (ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
          ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
          ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) (24 * (count - 1)) ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + BitVec.ofNat 64 (24 + 24 * (count - 1)))
            (24 * (11 - (lKeys.length + count))) ∗
          ptsTo leftPtr .full lVals.flatten ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) (32 * (count - 1)) ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + BitVec.ofNat 64 (32 + 32 * (count - 1)))
            (32 * (11 - (lKeys.length + count))) ∗
          ptsTo (rightPtr + 0x168#64) .full (rKeys.take (count - 1)).flatten ∗
          ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full (rKeys.drop count).flatten ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
          ptsTo rightPtr .full (rVals.take (count - 1)).flatten ∗
          ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
          ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗ F))) ?_
  generalize hF0 :
    (ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
     ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) (24 * (count - 1)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + BitVec.ofNat 64 (24 + 24 * (count - 1)))
       (24 * (11 - (lKeys.length + count))) ∗
     ptsTo leftPtr .full lVals.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) (32 * (count - 1)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + BitVec.ofNat 64 (32 + 32 * (count - 1)))
       (32 * (11 - (lKeys.length + count))) ∗
     ptsTo (rightPtr + 0x168#64) .full (rKeys.take (count - 1)).flatten ∗
     ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full (rKeys.drop count).flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
     ptsTo rightPtr .full (rVals.take (count - 1)).flatten ∗
     ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
     ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗ F) = F0
  have hBv24 : ∀ n : Nat, n ≤ 12 →
      (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 3 = BitVec.ofNat 64 (24 * n) := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hBv32 : ∀ n : Nat, n ≤ 12 →
      BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hBvMul24 : ∀ n : Nat, n ≤ 12 →
      BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]; omega
  have hBv24Sub : BitVec.ofNat 64 (24 * count) - 24#64 = BitVec.ofNat 64 (24 * (count - 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hBv32Sub : BitVec.ofNat 64 (32 * count) - 32#64 = BitVec.ofNat 64 (32 * (count - 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hBvZext32 : ((BitVec.ofNat 64 lKeys.length).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 lKeys.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  -- Syntactic address equations matching exact expressions produced by `blk 2`
  have hA_rv : rightPtr + BitVec.ofNat 64 (32 * (count - 1)) =
      rightPtr + (BitVec.ofNat 64 count <<< 5 - 32#64) := by
    rw [hBv32 count (by omega), hBv32Sub]
  have hA_rk : rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1)) =
      rightPtr + 0x168#64 + ((BitVec.ofNat 64 count + BitVec.ofNat 64 count <<< 1) <<< 3 - 24#64) := by
    rw [hBv24 count (by omega), hBv24Sub]
  have hA_pkLo : parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) =
      parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x168#64 := by
    rw [hBvMul24 leftEdgeIdx (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (parentPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hA_pkHi : parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 16#64 =
      parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x178#64 := by
    rw [hBvMul24 leftEdgeIdx (by omega), BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg (parentPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hA_pv : parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) =
      parentPtr + BitVec.ofNat 64 leftEdgeIdx <<< 5 := by
    rw [hBv32 leftEdgeIdx (by omega)]
  have hA_lkLo : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) =
      leftPtr + ((BitVec.ofNat 64 lKeys.length).truncate 32).zeroExtend 64 * 24#64 + 0x168#64 := by
    rw [hBvZext32, hBvMul24 lKeys.length (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hA_lkHi : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64 =
      leftPtr + ((BitVec.ofNat 64 lKeys.length).truncate 32).zeroExtend 64 * 24#64 + 0x178#64 := by
    rw [hBvZext32, hBvMul24 lKeys.length (by omega), BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hA_lv : leftPtr + BitVec.ofNat 64 (32 * lKeys.length) =
      leftPtr + BitVec.ofNat 64 lKeys.length <<< 5 := by
    rw [hBv32 lKeys.length (by omega)]
  rw [hA_pkHi, hA_pkLo, hA_pv, hA_rk, hA_rv, hA_lkHi, hA_lkLo, hA_lv]
  prog_enter
  prog_steps_block
  -- Reclaim 10 touched stack slots + rejoin 6 swapped 24B/32B slots
  have hEnc128 : ∀ p v, ptsTo p .full (Val.encodeLE MemW.w128 (Val.v128 v)) = ptsToU128 p .full v :=
    fun _ _ => rfl
  have hEnc64 : ∀ p v, ptsTo p .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 p .full v :=
    fun _ _ => rfl
  have hEnc16 : ∀ p v, ptsTo p .full (Val.encodeLE MemW.w16 (Val.int W.w16 v)) = ptsToU16 p .full v :=
    fun _ _ => rfl
  have hLe128 : ∀ p v, ptsTo p .full (AsmCore.leBytes128 v) = ptsToU128 p .full v :=
    fun _ _ => rfl
  have hLe64 : ∀ p v, ptsTo p .full (AsmCore.leBytes64 v) = ptsToU64 p .full v :=
    fun _ _ => rfl
  have hLe16 : ∀ p v, ptsTo p .full (AsmCore.leBytes16 v) = ptsToU16 p .full v :=
    fun _ _ => rfl
  simp only [hEnc128, hEnc64, hLe128, hLe64, hLe16, bv64_trunc16_ofNat]
  -- Normalize `env` expressions for Calls 1..4
  have hAdd1L : BitVec.ofNat 64 lKeys.length + 1#64 = BitVec.ofNat 64 (lKeys.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hC1Dst : leftPtr + ((BitVec.ofNat 64 lKeys.length).truncate 32).zeroExtend 64 * 24#64 + 384#64 =
      leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64 := by
    rw [hBvZext32, hBvMul24 lKeys.length (by omega), BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [← hA_pkHi, ← hA_pkLo, ← hA_pv, ← hA_rk, ← hA_rv, ← hA_lkHi, ← hA_lkLo, ← hA_lv,
      ← hF0, hC1Dst, hBv24 count (by omega), hBv24Sub, hBv32 count (by omega), hBv32Sub, hAdd1L]
  -- Rejoin 24B/32B swapped slots into whole `ptsTo` slices
  have hParKJoin : (ptsToU128 (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full rkLo ∗
      ptsToU64 (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 16#64) .full rkHi) =
      ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) := by
    rw [ptsTo_24_join_v128_u64, ← hrkLo, ← hrkHi, leBytes128_append_leBytes64_of_len24 hRKGetLen]
  have hParVJoin : (ptsToU128 (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full rvLo ∗
      ptsToU128 (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) + 16#64) .full rvHi) =
      ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) := by
    rw [ptsTo_32_join_v128_v128, ← hrvLo, ← hrvHi, leBytes128_append_leBytes128_of_len32 hRVGetLen]
  have hLeftKJoin : (ptsToU128 (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full skLo ∗
      ptsToU64 (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full skHi) =
      ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full sepK := by
    rw [ptsTo_24_join_v128_u64, ← hskLo, ← hskHi, leBytes128_append_leBytes64_of_len24 hSepKLen]
  have hLeftVJoin : (ptsToU128 (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full svLo ∗
      ptsToU128 (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full svHi) =
      ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full sepV := by
    rw [ptsTo_32_join_v128_v128, ← hsvLo, ← hsvHi, leBytes128_append_leBytes128_of_len32 hSepVLen]
  have hRightKJoin : (ptsToU128 (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full rkLo ∗
      ptsToU64 (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1)) + 16#64) .full rkHi) =
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full (rKeys.getD (count - 1) []) := by
    rw [ptsTo_24_join_v128_u64, ← hrkLo, ← hrkHi, leBytes128_append_leBytes64_of_len24 hRKGetLen]
  have hRightVJoin : (ptsToU128 (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full rvLo ∗
      ptsToU128 (rightPtr + BitVec.ofNat 64 (32 * (count - 1)) + 16#64) .full rvHi) =
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full (rVals.getD (count - 1) []) := by
    rw [ptsTo_32_join_v128_v128, ← hrvLo, ← hrvHi, leBytes128_append_leBytes128_of_len32 hRVGetLen]
  -- Call 1: memcpy(left.keys[lLen + 1], right.keys[0], 24 * (count - 1))
  have hModLe : ∀ a b : BitVec 64, (a + b).toNat ≤ a.toNat + b.toNat := fun a b => by
    simp [BitVec.toNat_add]; exact Nat.mod_le _ _
  have hOf : ∀ n : Nat, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hC1Len : (rKeys.take (count - 1)).flatten.length = 24 * (count - 1) := by
    rw [allLen_flatten_length (allLen_take hRKAll _), List.length_take_of_le (by omega)]
  have hC1BoundL : (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64).toNat +
      (BitVec.ofNat 64 (24 * (count - 1))).toNat ≤ 2 ^ 64 := by
    have h1 := hModLe (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 24#64
    have h2 := hModLe leftPtr (BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
    rw [hOf (24 * (count - 1)) (by omega)]
    rw [show (24#64 : BitVec 64).toNat = 24 from rfl] at h1
    rw [hOf (0x168 + 24 * lKeys.length) (by omega)] at h2
    omega
  have hC1BoundR : (rightPtr + 0x168#64).toNat + (BitVec.ofNat 64 (24 * (count - 1))).toNat ≤ 2 ^ 64 := by
    have h1 := hModLe rightPtr 0x168#64
    rw [hOf (24 * (count - 1)) (by omega)]
    rw [show (0x168#64 : BitVec 64).toNat = 360 from rfl] at h1
    omega
  -- Bundle all 16 atoms untouched by Calls 1..4 & `leftH`/`rightH` loads into opaque `F2`
  let F2body : SepProp :=
    ptsToU64 ctxPtr .full parentPtr ∗
    ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) ∗
    ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full sepK ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + BitVec.ofNat 64 (24 + 24 * (count - 1)))
      (24 * (11 - (lKeys.length + count))) ∗
    ptsTo leftPtr .full lVals.flatten ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full sepV ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + BitVec.ofNat 64 (32 + 32 * (count - 1)))
      (32 * (11 - (lKeys.length + count))) ∗
    ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
    ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗ F
  refine Entails.trans (by
    dsimp only [F2body]
    rw [← hParKJoin, ← hParVJoin, ← hLeftKJoin, ← hLeftVJoin, ← hRightKJoin, ← hRightVJoin]
    sep_perm : _ ⊢
      (ptsToU128 (ab 0) .full rvLo ∗ ptsToU128 (ab 0 + 16#64) .full rvHi ∗
       ptsToU128 (ab 0 + 32#64) .full skLo ∗ ptsToU64 (ab 0 + 48#64) .full skHi ∗
       ptsToU128 (ab 0 + 56#64) .full svLo ∗ ptsToU128 (ab 0 + 72#64) .full svHi ∗
       ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToU128 (ab 0 + 96#64) .full skLo ∗
       ptsToU64 (ab 0 + 112#64) .full skHi ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
       ptsToU128 (ab 0 + 128#64) .full svLo ∗ ptsToU128 (ab 0 + 144#64) .full svHi) ∗
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) (24 * (count - 1)) ∗
       ptsTo (rightPtr + 0x168#64) .full (rKeys.take (count - 1)).flatten ∗
       ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
       ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) (32 * (count - 1)) ∗
       ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full (rKeys.getD (count - 1) []) ∗
       ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full (rKeys.drop count).flatten ∗
       ptsTo rightPtr .full (rVals.take (count - 1)).flatten ∗
       ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full (rVals.getD (count - 1) []) ∗
       ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten ∗ F2body)) ?_
  generalize hF2 : F2body = F2
  refine wpProgOps_call_ext_gpr0_bupd (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemcpy) (cc := 1) (nArgs := 3)
    (preFn := bsrMemcpyPre (rKeys.take (count - 1)).flatten)
    (postFn := bsrMemcpyPost (rKeys.take (count - 1)).flatten)
    (F := ptsToUninit (ab 0) 160 ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) (32 * (count - 1)) ∗
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full (rKeys.getD (count - 1) []) ∗
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full (rKeys.drop count).flatten ∗
      ptsTo rightPtr .full (rVals.take (count - 1)).flatten ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full (rVals.getD (count - 1) []) ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten ∗ F2)
    (xs := [leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64,
            rightPtr + 0x168#64, BitVec.ofNat 64 (24 * (count - 1))])
    rfl (bsrExt_memcpy plCanon _) rfl rfl ?_ ?_
  · refine Entails.trans (bupd_sep_pair (bsr_stack160_reclaim (ab 0) rvLo rvHi skLo svLo svHi skHi)
      (bupd_intro _)) ?_
    refine bupd_mono ?_
    simp only [bsrMemcpyPre, hOf (24 * (count - 1)) (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) (24 * (count - 1)) ∗
       ptsTo (rightPtr + 0x168#64) .full (rKeys.take (count - 1)).flatten) ∗ _) ?_
    exact sepConj_mono (pure_sepConj_intro_left
      ⟨hC1Len, by rwa [hOf (24 * (count - 1)) (by omega)] at hC1BoundL,
        by rwa [hOf (24 * (count - 1)) (by omega)] at hC1BoundR⟩ Entails.rfl) Entails.rfl
  -- After Call 1: step to Call 2 (memcpy vals)
  dsimp only [bsrMemcpyPost]
  prog_steps_block
  rw [hBv32 (lKeys.length + 1) (by omega)]
  have hC2Dst : leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1)) =
      leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  rw [hC2Dst, hBv32Sub]
  have hC2Len : (rVals.take (count - 1)).flatten.length = 32 * (count - 1) := by
    rw [allLen_flatten_length (allLen_take hRVAll _), List.length_take_of_le (by omega)]
  have hC2BoundL : (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64).toNat +
      (BitVec.ofNat 64 (32 * (count - 1))).toNat ≤ 2 ^ 64 := by
    have h1 := hModLe (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 32#64
    have h2 := hModLe leftPtr (BitVec.ofNat 64 (32 * lKeys.length))
    rw [hOf (32 * (count - 1)) (by omega)]
    rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at h1
    rw [hOf (32 * lKeys.length) (by omega)] at h2
    omega
  have hC2BoundR : rightPtr.toNat + (BitVec.ofNat 64 (32 * (count - 1))).toNat ≤ 2 ^ 64 := by
    rw [hOf (32 * (count - 1)) (by omega)]; omega
  refine wpProgOps_call_ext_gpr0 (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemcpy) (cc := 1) (nArgs := 3)
    (preFn := bsrMemcpyPre (rVals.take (count - 1)).flatten)
    (postFn := bsrMemcpyPost (rVals.take (count - 1)).flatten)
    (F := ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
      ptsTo (rightPtr + 0x168#64) .full (rKeys.take (count - 1)).flatten ∗
      ptsToUninit (ab 0) 160 ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full (rKeys.getD (count - 1) []) ∗
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full (rKeys.drop count).flatten ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full (rVals.getD (count - 1) []) ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten ∗ F2)
    (xs := [leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64,
            rightPtr, BitVec.ofNat 64 (32 * (count - 1))])
    rfl (bsrExt_memcpy plCanon _) rfl rfl ?_ ?_
  · simp only [bsrMemcpyPre, hOf (32 * (count - 1)) (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) (32 * (count - 1)) ∗
       ptsTo rightPtr .full (rVals.take (count - 1)).flatten) ∗ _) ?_
    exact sepConj_mono (pure_sepConj_intro_left
      ⟨hC2Len, by rwa [hOf (32 * (count - 1)) (by omega)] at hC2BoundL,
        by rwa [hOf (32 * (count - 1)) (by omega)] at hC2BoundR⟩ Entails.rfl) Entails.rfl
  -- After Call 2: rejoin `rKeys.flatten` and `rVals.flatten`, step to Call 3 (memmove keys)
  dsimp only [bsrMemcpyPost]
  prog_steps_block
  rw [hBv24 (rKeys.length - count) (by omega)]
  have hSplitRK' := hSplitRK.symm
  have hSplitRV' : (ptsTo rightPtr .full (rVals.take (count - 1)).flatten ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full (rVals.getD (count - 1) []) ∗
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full (rVals.drop count).flatten) =
      ptsTo rightPtr .full rVals.flatten := by
    simpa [BitVec.add_zero] using hSplitRV.symm
  have hRKFlatLen : rKeys.flatten.length = 24 * rKeys.length := allLen_flatten_length hRKAll
  have hRVFlatLen : rVals.flatten.length = 32 * rKeys.length := by
    rw [allLen_flatten_length hRVAll, hRVLen]
  -- Call 3: memmove(right.keys, right.keys + 24*count, 24*(rLen - count))
  refine wpProgOps_call_ext_gpr0 (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemmove) (cc := 1) (nArgs := 3)
    (preFn := bsrMemmovePre (rightPtr + 0x168#64, rKeys.flatten, 0, 24 * count))
    (postFn := bsrMemmovePost (rightPtr + 0x168#64, rKeys.flatten, 0, 24 * count))
    (F := ptsTo rightPtr .full rVals.flatten ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) .full (rVals.take (count - 1)).flatten ∗
      ptsToUninit (ab 0) 160 ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗ F2)
    (xs := [rightPtr + 0x168#64, rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count),
            BitVec.ofNat 64 (24 * (rKeys.length - count))])
    rfl (bsrExt_memmove plCanon _ _ _ _) rfl rfl ?_ ?_
  · simp only [bsrMemmovePre]
    refine Entails.trans (by rw [← hSplitRK', ← hSplitRV']; sep_perm :
      _ ⊢ ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        (ptsTo rightPtr .full rVals.flatten ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) .full (rVals.take (count - 1)).flatten ∗
         ptsToUninit (ab 0) 160 ∗
         ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
         ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗ F2)) ?_
    refine sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl
    refine ⟨by simp, trivial, by rw [hRKFlatLen, hOf _ (by omega)]; omega,
      by rw [hRKFlatLen, hOf _ (by omega)]; omega,
      by rw [hOf _ (by omega)]; omega, ?_⟩
    have h1 := hModLe rightPtr 0x168#64
    rw [show (0x168#64 : BitVec 64).toNat = 360 from rfl] at h1
    rw [hRKFlatLen]; omega
  -- After Call 3: step to Call 4 (memmove vals)
  dsimp only [bsrMemmovePost]
  prog_steps_block
  rw [hBv32 (rKeys.length - count) (by omega)]
  refine wpProgOps_call_ext_gpr0 (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemmove) (cc := 1) (nArgs := 3)
    (preFn := bsrMemmovePre (rightPtr, rVals.flatten, 0, 32 * count))
    (postFn := bsrMemmovePost (rightPtr, rVals.flatten, 0, 32 * count))
    (F := ptsTo (rightPtr + 0x168#64) .full
        (AtomSep.Pure.writeSlice rKeys.flatten 0
          (AtomSep.Pure.readSlice rKeys.flatten (24 * count)
            (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat)) ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) .full (rVals.take (count - 1)).flatten ∗
      ptsToUninit (ab 0) 160 ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗ F2)
    (xs := [rightPtr, rightPtr + BitVec.ofNat 64 (32 * count),
            BitVec.ofNat 64 (32 * (rKeys.length - count))])
    rfl (bsrExt_memmove plCanon _ _ _ _) rfl rfl ?_ ?_
  · simp only [bsrMemmovePre]
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo rightPtr .full rVals.flatten ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl
    exact ⟨by simp, trivial, by rw [hRVFlatLen, hOf _ (by omega)]; omega,
      by rw [hRVFlatLen, hOf _ (by omega)]; omega,
      by rw [hOf _ (by omega)]; omega, by rw [hRVFlatLen]; omega⟩
  -- After Call 4: repack via `bupd` (absorbed by `leftH` load), load `leftH`/`rightH`, jump to `blk 3`
  dsimp only [bsrMemmovePost]
  subst hF2
  dsimp only [F2body]
  have hRep := bsr_blk2_repack leftPtr rightPtr count sepK sepV lVals lKeys rVals rKeys
    hC1 hCr hLCap hRCap hSepKLen hSepVLen hLKAll hLVLen hLVAll hRKAll hRVLen hRVAll
  prog_pure_n 2
  refine Entails.trans ?_
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp
      (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o)).logic _
      (instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full sepK ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64) .full (rKeys.take (count - 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + BitVec.ofNat 64 (24 + 24 * (count - 1)))
       (24 * (11 - (lKeys.length + count))) ∗
     ptsTo leftPtr .full lVals.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full sepV ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64) .full (rVals.take (count - 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + BitVec.ofNat 64 (32 + 32 * (count - 1)))
       (32 * (11 - (lKeys.length + count))) ∗
     ptsTo (rightPtr + 0x168#64) .full
       (AtomSep.Pure.writeSlice rKeys.flatten 0
         (AtomSep.Pure.readSlice rKeys.flatten (24 * count)
           (BitVec.ofNat 64 (24 * (rKeys.length - count))).toNat)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
     ptsTo rightPtr .full
       (AtomSep.Pure.writeSlice rVals.flatten 0
         (AtomSep.Pure.readSlice rVals.flatten (32 * count)
           (BitVec.ofNat 64 (32 * (rKeys.length - count))).toNat)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length))) ∗ _) ?_
  refine Entails.trans (bupd_sep_pair hRep (bupd_intro _)) ?_
  refine bupd_mono ?_
  prog_steps_block
  refine Entails.trans ?_ hCont
  sep_perm

private theorem ptsTo_edges_cons {base : BitVec 64} {c : BitVec 64} {cs : List (BitVec 64)}
    (h64 : 8 + 8 * cs.length ≤ 2 ^ 64) :
    ptsTo base .full ((c :: cs).map AsmCore.leBytes64).flatten =
      (ptsToU64 base .full c ∗ ptsTo (base + 8#64) .full (cs.map AsmCore.leBytes64).flatten) := by
  simp only [List.map_cons, List.flatten_cons]
  have hLen1 : (AsmCore.leBytes64 c).length = 8 := by simp
  have hLen2 : (cs.map AsmCore.leBytes64).flatten.length = 8 * cs.length := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map]
  rw [ptsTo_append (by rw [hLen1, hLen2]; exact h64), hLen1]
  rfl

private theorem bsr_internal_blk5_wp {onExit : ProcessOutcome → Prop} (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (leftPtr rightPtr : BitVec 64) (lLen rLen count : Nat)
    (lEdges rEdges : List (BitVec 64))
    (hC1 : 1 ≤ count) (hC5 : count ≤ 5) (hCr : count ≤ rLen)
    (hLCap : lLen + count ≤ 11) (hRCap : rLen ≤ 11)
    (hLELen : lEdges.length = lLen + 1) (hRELen : rEdges.length = rLen + 1)
    (post tailPost : List Val → SepProp) (F : SepProp)
    (hDone :
      (BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lEdges rEdges count) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rEdges count) ∗
       BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) (rEdges.take count) ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.drop count) ∗ F) ⊢ post []) :
    (BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 5
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lLen), .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 (rLen - count)),
         .int .w64 (BitVec.ofNat 64 (lLen + 1))] := by
  unfold BTreeRawEdgesSlotsAt
  simp only [show btreeLayout24x32.edgesOff = 0x278 from rfl,
    show btreeLayout24x32.internalBytes = 728 from rfl,
    show BTREE_MAX_EDGES = 12 from rfl, hLELen, hRELen]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leftPtr.toNat + 728 ≤ 2 ^ 64 ∧ lLen + 1 ≤ 12⌝ ∗
    ⌜rightPtr.toNat + 728 ≤ 2 ^ 64 ∧ rLen + 1 ≤ 12⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hLInt, _⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hRInt, _⟩ => ?_
  have hModLe : ∀ a b : BitVec 64, (a + b).toNat ≤ a.toNat + b.toNat := fun a b => by
    simp [BitVec.toNat_add]; exact Nat.mod_le _ _
  have hOf : ∀ n : Nat, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hShl3 : ∀ n : Nat, n ≤ 12 → BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  -- Split `left` edge uninit into `8 * count` + remaining uninit
  have hLUninitSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) (8 * (12 - (lLen + 1))) =
        (ptsToUninit (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) (8 * count) ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)))
           (8 * (12 - (lLen + 1 + count)))) := by
    have hLenEq : 8 * (12 - (lLen + 1)) = 8 * count + 8 * (12 - (lLen + 1 + count)) := by omega
    rw [hLenEq, ptsToUninit_add (by omega)]
    have hA1 : leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1)) =
        leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA2 : leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1)) + BitVec.ofNat 64 (8 * count) =
        leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (leftPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [hA2, hA1]
  -- Split `right` edges and parent headers at `count`
  have hREdgeSplit := ptsTo_edges_split2 (base := rightPtr + 0x278#64) (es := rEdges) (c := count)
    (by omega) (by omega)
  have hHdrSplit : BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges =
      (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.take count) ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr count (rEdges.drop count)) := by
    have h1 := BTreeParentHdrsAt_append btreeLayout24x32 rightPtr 0 (rEdges.take count) (rEdges.drop count)
    rw [List.take_append_drop, List.length_take_of_le (by omega), Nat.zero_add] at h1
    exact h1
  rw [hLUninitSplit, hREdgeSplit, hHdrSplit]
  -- Step `blk 5` up to Call 5 (`memcpy` edges)
  prog_enter
  prog_steps_block
  rw [hShl3 count (by omega), hShl3 (lLen + 1) (by omega)]
  have hC5Len : ((rEdges.take count).map AsmCore.leBytes64).flatten.length = 8 * count := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map,
        List.length_take_of_le (by omega)]
  have hC5BoundL : (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))).toNat +
      (BitVec.ofNat 64 (8 * count)).toNat ≤ 2 ^ 64 := by
    have h1 := hModLe (leftPtr + 0x278#64) (BitVec.ofNat 64 (8 * (lLen + 1)))
    have h2 := hModLe leftPtr 0x278#64
    rw [show (0x278#64 : BitVec 64).toNat = 632 from rfl] at h2
    rw [hOf (8 * (lLen + 1)) (by omega)] at h1
    rw [hOf (8 * count) (by omega)]
    omega
  have hC5BoundR : (rightPtr + 0x278#64).toNat + (BitVec.ofNat 64 (8 * count)).toNat ≤ 2 ^ 64 := by
    have h1 := hModLe rightPtr 0x278#64
    rw [show (0x278#64 : BitVec 64).toNat = 632 from rfl] at h1
    rw [hOf (8 * count) (by omega)]
    omega
  -- Bundle untouched edge/pad atoms into opaque `FE` during Calls 5..6
  let FEbody : SepProp :=
    btreeLayout24x32.internalPadOwn leftPtr ∗
    btreeLayout24x32.internalPadOwn rightPtr ∗
    ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)))
      (8 * (12 - (lLen + 1 + count))) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1))) (8 * (12 - (rLen + 1))) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.take count) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr count (rEdges.drop count) ∗ F
  refine Entails.trans (by dsimp only [FEbody]; sep_perm :
    _ ⊢ ptsToUninit (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) (8 * count) ∗
      ptsTo (rightPtr + 0x278#64) .full ((rEdges.take count).map AsmCore.leBytes64).flatten ∗
      ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * count)) .full
        ((rEdges.drop count).map AsmCore.leBytes64).flatten ∗ FEbody) ?_
  generalize hFE : FEbody = FE
  -- Call 5: memcpy(left.edges[lLen + 1], right.edges[0], 8 * count)
  refine wpProgOps_call_ext_gpr0 (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemcpy) (cc := 1) (nArgs := 3)
    (preFn := bsrMemcpyPre ((rEdges.take count).map AsmCore.leBytes64).flatten)
    (postFn := bsrMemcpyPost ((rEdges.take count).map AsmCore.leBytes64).flatten)
    (F := ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * count)) .full
        ((rEdges.drop count).map AsmCore.leBytes64).flatten ∗ FE)
    (xs := [leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1)),
            rightPtr + 0x278#64, BitVec.ofNat 64 (8 * count)])
    rfl (bsrExt_memcpy plCanon _) rfl rfl ?_ ?_
  · simp only [bsrMemcpyPre, hOf (8 * count) (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) (8 * count) ∗
       ptsTo (rightPtr + 0x278#64) .full ((rEdges.take count).map AsmCore.leBytes64).flatten) ∗ _) ?_
    exact sepConj_mono (pure_sepConj_intro_left
      ⟨hC5Len, by rwa [hOf (8 * count) (by omega)] at hC5BoundL,
        by rwa [hOf (8 * count) (by omega)] at hC5BoundR⟩ Entails.rfl) Entails.rfl
  -- After Call 5: step to Call 6 (memmove right.edges)
  dsimp only [bsrMemcpyPost]
  prog_steps_block
  rw [hShl3 (rLen - count) (by omega)]
  have hC6LenEq : BitVec.ofNat 64 (8 * (rLen - count)) + 8#64 =
      BitVec.ofNat 64 (8 * (rLen + 1 - count)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hC6LenEq]
  have hREFlatLen : (rEdges.map AsmCore.leBytes64).flatten.length = 8 * (rLen + 1) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, hRELen]
  have hREJoin := hREdgeSplit.symm
  -- Call 6: memmove(right.edges, right.edges + 8*count, 8*(rLen + 1 - count))
  refine wpProgOps_call_ext_gpr0 (P := bsrProg) (ext := bsrExt plCanon)
    (sym := bsrSymMemmove) (cc := 1) (nArgs := 3)
    (preFn := bsrMemmovePre (rightPtr + 0x278#64, (rEdges.map AsmCore.leBytes64).flatten, 0, 8 * count))
    (postFn := bsrMemmovePost (rightPtr + 0x278#64, (rEdges.map AsmCore.leBytes64).flatten, 0, 8 * count))
    (F := ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) .full
        ((rEdges.take count).map AsmCore.leBytes64).flatten ∗ FE)
    (xs := [rightPtr + 0x278#64, rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * count),
            BitVec.ofNat 64 (8 * (rLen + 1 - count))])
    rfl (bsrExt_memmove plCanon _ _ _ _) rfl rfl ?_ ?_
  · simp only [bsrMemmovePre]
    refine Entails.trans (by rw [← hREJoin]; sep_perm :
      _ ⊢ ptsTo (rightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl
    refine ⟨by simp, trivial, by rw [hREFlatLen, hOf _ (by omega)]; omega,
      by rw [hREFlatLen, hOf _ (by omega)]; omega,
      by rw [hOf _ (by omega)]; omega, ?_⟩
    have h1 := hModLe rightPtr 0x278#64
    rw [show (0x278#64 : BitVec 64).toNat = 632 from rfl] at h1
    rw [hREFlatLen]; omega
  -- After Call 6: repack `right.edges` via `bupd` (absorbed by stolen-child-0 load!)
  dsimp only [bsrMemmovePost]
  subst hFE
  dsimp only [FEbody]
  have hRepRE :
      (ptsTo (rightPtr + 0x278#64) .full
          (AtomSep.Pure.writeSlice (rEdges.map AsmCore.leBytes64).flatten 0
            (AtomSep.Pure.readSlice (rEdges.map AsmCore.leBytes64).flatten (8 * count)
              (BitVec.ofNat 64 (8 * (rLen + 1 - count))).toNat)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1))) (8 * (12 - (rLen + 1)))) ⊢
      |==> (ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
            ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)))
              (8 * (12 - (rLen + 1 - count)))) := by
    rw [hOf (8 * (rLen + 1 - count)) (by omega)]
    have hE := ptsTo_edges_memmove_repack (base := rightPtr + 0x278#64) (re := rEdges) (c := count)
      (by rw [hRELen]; omega) (by rw [hRELen]; omega)
    rw [hRELen] at hE
    have h2 : rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * (rLen + 1 - count)) =
        rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h4 : ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count))) (8 * count) ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1))) (8 * (12 - (rLen + 1))) =
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)))
          (8 * (12 - (rLen + 1 - count))) := by
      have hSum : 8 * count + 8 * (12 - (rLen + 1)) = 8 * (12 - (rLen + 1 - count)) := by omega
      rw [← hSum, ptsToUninit_add (by omega)]
      have hA : rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)) + BitVec.ofNat 64 (8 * count) =
          rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        apply congrArg (rightPtr + ·); apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      rw [hA]
    rw [h2] at hE
    refine Entails.trans (bupd_sep_pair hE (bupd_intro _)) ?_
    refine bupd_mono ?_
    rw [← h4]; unfold bsrNewRightEdges; sep_perm
  refine Entails.trans ?_
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp
      (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o)).logic _
      (instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (rightPtr + 0x278#64) .full
        (AtomSep.Pure.writeSlice (rEdges.map AsmCore.leBytes64).flatten 0
          (AtomSep.Pure.readSlice (rEdges.map AsmCore.leBytes64).flatten (8 * count)
            (BitVec.ofNat 64 (8 * (rLen + 1 - count))).toNat)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1))) (8 * (12 - (rLen + 1)))) ∗ _) ?_
  refine Entails.trans (bupd_sep_pair hRepRE (bupd_intro _)) ?_
  refine bupd_mono ?_
  -- Build shared `blk 10` continuation `hGo10` (rejoins `left.edges` + runs counted loop on `right.edges`)
  let F10 : SepProp :=
    btreeLayout24x32.internalPadOwn leftPtr ∗
    btreeLayout24x32.internalPadOwn rightPtr ∗
    ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)))
      (8 * (12 - (lLen + 1 + count))) ∗
    ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)))
      (8 * (12 - (rLen + 1 - count))) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr count (rEdges.drop count) ∗ F
  have hGo10 :
      (ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) .full
          ((rEdges.take count).map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) (rEdges.take count) ∗ F10) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o))
        .erased (bsrExt plCanon) cfg btreeMap24x32BulkStealRight_l2 ab post tailPost
        (fun o _ => onExit o) 10
        [.int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (rLen - count))] := by
    dsimp only [F10]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr count (rEdges.drop count) ∗ _) ?_
    refine bsr_blk10_wp plCanon cfg ab rightPtr rLen count rEdges hCr hRCap hRELen post tailPost _ ?_
    refine Entails.trans ?_ hDone
    have hJoinLE := ptsTo_edges_join (base := leftPtr + 0x278#64)
      (le := lEdges) (re := rEdges) (c := count) (by rw [hLELen]; omega)
    rw [hLELen] at hJoinLE
    have hNLEN : (bsrNewLeftEdges lEdges rEdges count).length = lLen + 1 + count := by
      have hTk : (rEdges.take count).length = count := List.length_take_of_le (by rw [hRELen]; omega)
      simp only [bsrNewLeftEdges, List.length_append, hLELen, hTk]
    have hNREN : (bsrNewRightEdges rEdges count).length = rLen + 1 - count := by
      simp [bsrNewRightEdges, hRELen]
    have hPackLE :
        (btreeLayout24x32.internalPadOwn leftPtr ∗
         ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
         ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) .full
           ((rEdges.take count).map AsmCore.leBytes64).flatten ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)))
           (8 * (12 - (lLen + 1 + count)))) ⊢
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lEdges rEdges count) := by
      unfold BTreeRawEdgesSlotsAt
      simp only [show btreeLayout24x32.edgesOff = 0x278 from rfl,
        show btreeLayout24x32.internalBytes = 728 from rfl,
        show BTREE_MAX_EDGES = 12 from rfl, hNLEN]
      refine pure_sepConj_intro_left ⟨hLInt, by omega⟩ ?_
      rw [← hJoinLE]; sep_perm
    have hPackRE :
        (btreeLayout24x32.internalPadOwn rightPtr ∗
         ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)))
           (8 * (12 - (rLen + 1 - count)))) ⊢
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rEdges count) := by
      unfold BTreeRawEdgesSlotsAt
      simp only [show btreeLayout24x32.edgesOff = 0x278 from rfl,
        show btreeLayout24x32.internalBytes = 728 from rfl,
        show BTREE_MAX_EDGES = 12 from rfl, hNREN]
      exact pure_sepConj_intro_left ⟨hRInt, by omega⟩ Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (btreeLayout24x32.internalPadOwn leftPtr ∗
       ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
       ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) .full
         ((rEdges.take count).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + count)))
         (8 * (12 - (lLen + 1 + count)))) ∗
      (btreeLayout24x32.internalPadOwn rightPtr ∗
       ptsTo (rightPtr + 0x278#64) .full ((bsrNewRightEdges rEdges count).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 - count)))
         (8 * (12 - (rLen + 1 - count)))) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPackLE (sepConj_mono hPackRE Entails.rfl)) ?_
    sep_perm
  -- Hide `F10` so the 5-way unrolled stolen-children reparenting (`blk 5..9`) only sees 2 atoms!
  refine Entails.trans (by dsimp only [F10]; sep_perm : _ ⊢
    ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + 1))) .full
      ((rEdges.take count).map AsmCore.leBytes64).flatten ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.take count) ∗ F10) ?_
  generalize hF10 : F10 = F10'
  rw [hF10] at hGo10
  -- Peel `stolen := rEdges.take count` (`1 ≤ stolen.length ≤ 5`)
  have hStolenLen : (rEdges.take count).length = count := List.length_take_of_le (by omega)
  generalize hStolen : rEdges.take count = stolen at hStolenLen hGo10 ⊢
  have hU64 : ∀ p v, ptsTo p .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 p .full v :=
    fun _ _ => rfl
  have hU16 : ∀ p v, ptsTo p .full (Val.encodeLE MemW.w16 (Val.int W.w16 v)) = ptsToU16 p .full v :=
    fun _ _ => rfl
  have hAddrK : ∀ k : Nat, lLen + k ≤ 12 →
      leftPtr + 0x278#64 + (BitVec.ofNat 64 lLen + BitVec.ofNat 64 k) <<< 3 =
        leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen + k)) := by
    intro k hk
    have hAdd : BitVec.ofNat 64 lLen + BitVec.ofNat 64 k = BitVec.ofNat 64 (lLen + k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hAdd, hShl3 (lLen + k) (by omega)]
  have hStepAddr : ∀ n : Nat, n ≤ 12 →
      leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * n) + 8#64 =
        leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (n + 1)) := by
    intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (leftPtr + 0x278#64 + ·)
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hAddK : ∀ k : Nat, (BitVec.ofNat 64 lLen + BitVec.ofNat 64 k).truncate 16 =
      BitVec.ofNat 16 (lLen + k) := by
    intro k
    have hAdd : BitVec.ofNat 64 lLen + BitVec.ofNat 64 k = BitVec.ofNat 64 (lLen + k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hAdd]; exact bv64_trunc16_ofNat _
  have hNeCount : ∀ k : Nat, k < count → (BitVec.ofNat 64 count == BitVec.ofNat 64 k) = false := by
    intro k hk; simp only [beq_eq_false_iff_ne, ne_eq]
    intro hEq; have hT := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat] at hT
    rw [Nat.mod_eq_of_lt (by omega : count < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hT
    omega
  -- Stolen child 0 (`blk 5`)
  rcases stolen with _ | ⟨c0, s1⟩
  · simp at hStolenLen; omega
  simp only [List.length_cons] at hStolenLen
  rw [ptsTo_edges_cons (by omega), BTreeParentHdrsAt_cons]
  unfold BTreeParentHdrAt BTreeParentIdxAt
  simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
  prog_steps_block
  simp only [hU64, hU16, bv64_trunc16_ofNat]
  by_cases hC1' : count = 1
  · subst hC1'
    have hs1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs1
    prog_branch_true by rfl
    refine Entails.trans ?_ hGo10
    rw [ptsTo_edges_cons (by omega), BTreeParentHdrsAt_cons]
    unfold BTreeParentHdrAt BTreeParentIdxAt
    simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr, BTreeParentHdrsAt_nil]
    sep_perm
  · prog_branch_false by exact hNeCount 1 (by omega)
    -- Stolen child 1 (`blk 6`)
    rcases s1 with _ | ⟨c1, s2⟩
    · simp at hStolenLen; omega
    simp only [List.length_cons] at hStolenLen
    rw [hStepAddr (lLen + 1) (by omega), show lLen + 1 + 1 = lLen + 2 by omega,
        ptsTo_edges_cons (by omega), BTreeParentHdrsAt_cons]
    unfold BTreeParentHdrAt BTreeParentIdxAt
    simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
    prog_enter
    prog_pure_n 7
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddrK 2 (by omega)]
    prog_steps_block
    simp only [hU64, hU16, hAddK]
    by_cases hC2' : count = 2
    · subst hC2'
      have hs2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs2
      prog_branch_true by rfl
      refine Entails.trans ?_ hGo10
      rw [ptsTo_edges_cons (by simp), hStepAddr (lLen + 1) (by omega),
          show lLen + 1 + 1 = lLen + 2 by omega, ptsTo_edges_cons (by simp),
          BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons]
      unfold BTreeParentHdrAt BTreeParentIdxAt
      simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr,
        BTreeParentHdrsAt_nil, show lLen + 1 + 1 = lLen + 2 by omega]
      sep_perm
    · prog_branch_false by exact hNeCount 2 (by omega)
      -- Stolen child 2 (`blk 7`)
      rcases s2 with _ | ⟨c2, s3⟩
      · simp at hStolenLen; omega
      simp only [List.length_cons] at hStolenLen
      rw [hStepAddr (lLen + 2) (by omega), show lLen + 2 + 1 = lLen + 3 by omega,
          ptsTo_edges_cons (by omega), BTreeParentHdrsAt_cons]
      unfold BTreeParentHdrAt BTreeParentIdxAt
      simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      prog_enter
      prog_pure_n 7
      rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddrK 3 (by omega)]
      prog_steps_block
      simp only [hU64, hU16, hAddK]
      by_cases hC3' : count = 3
      · subst hC3'
        have hs3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs3
        prog_branch_true by rfl
        refine Entails.trans ?_ hGo10
        rw [ptsTo_edges_cons (by simp), hStepAddr (lLen + 1) (by omega),
            show lLen + 1 + 1 = lLen + 2 by omega, ptsTo_edges_cons (by simp),
            hStepAddr (lLen + 2) (by omega), show lLen + 2 + 1 = lLen + 3 by omega,
            ptsTo_edges_cons (by simp),
            BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons]
        unfold BTreeParentHdrAt BTreeParentIdxAt
        simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr, BTreeParentHdrsAt_nil,
          show lLen + 1 + 1 = lLen + 2 by omega, show lLen + 2 + 1 = lLen + 3 by omega]
        sep_perm
      · prog_branch_false by exact hNeCount 3 (by omega)
        -- Stolen child 3 (`blk 8`)
        rcases s3 with _ | ⟨c3, s4⟩
        · simp at hStolenLen; omega
        simp only [List.length_cons] at hStolenLen
        rw [hStepAddr (lLen + 3) (by omega), show lLen + 3 + 1 = lLen + 4 by omega,
            ptsTo_edges_cons (by omega), BTreeParentHdrsAt_cons]
        unfold BTreeParentHdrAt BTreeParentIdxAt
        simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
        prog_enter
        prog_pure_n 7
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddrK 4 (by omega)]
        prog_steps_block
        simp only [hU64, hU16, hAddK]
        by_cases hC4' : count = 4
        · subst hC4'
          have hs4 : s4 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hs4
          prog_branch_true by rfl
          refine Entails.trans ?_ hGo10
          rw [ptsTo_edges_cons (by simp), hStepAddr (lLen + 1) (by omega),
              show lLen + 1 + 1 = lLen + 2 by omega, ptsTo_edges_cons (by simp),
              hStepAddr (lLen + 2) (by omega), show lLen + 2 + 1 = lLen + 3 by omega,
              ptsTo_edges_cons (by simp), hStepAddr (lLen + 3) (by omega),
              show lLen + 3 + 1 = lLen + 4 by omega, ptsTo_edges_cons (by simp),
              BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons,
              BTreeParentHdrsAt_cons]
          unfold BTreeParentHdrAt BTreeParentIdxAt
          simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr, BTreeParentHdrsAt_nil,
            show lLen + 1 + 1 = lLen + 2 by omega, show lLen + 2 + 1 = lLen + 3 by omega,
            show lLen + 3 + 1 = lLen + 4 by omega]
          sep_perm
        · prog_branch_false by exact hNeCount 4 (by omega)
          -- Stolen child 4 (`blk 9`, `count = 5`)
          rcases s4 with _ | ⟨c4, s5⟩
          · simp at hStolenLen; omega
          simp only [List.length_cons] at hStolenLen
          have hs5 : s5 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hs5
          rw [hStepAddr (lLen + 4) (by omega), show lLen + 4 + 1 = lLen + 5 by omega,
              ptsTo_edges_cons (by simp), BTreeParentHdrsAt_cons]
          unfold BTreeParentHdrAt BTreeParentIdxAt
          simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
          prog_enter
          prog_pure_n 6
          rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddrK 5 (by omega)]
          prog_steps_block
          simp only [hU64, hU16, hAddK]
          refine Entails.trans ?_ hGo10
          rw [ptsTo_edges_cons (by simp), hStepAddr (lLen + 1) (by omega),
              show lLen + 1 + 1 = lLen + 2 by omega, ptsTo_edges_cons (by simp),
              hStepAddr (lLen + 2) (by omega), show lLen + 2 + 1 = lLen + 3 by omega,
              ptsTo_edges_cons (by simp), hStepAddr (lLen + 3) (by omega),
              show lLen + 3 + 1 = lLen + 4 by omega, ptsTo_edges_cons (by simp),
              hStepAddr (lLen + 4) (by omega), show lLen + 4 + 1 = lLen + 5 by omega,
              ptsTo_edges_cons (by simp),
              BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons,
              BTreeParentHdrsAt_cons, BTreeParentHdrsAt_cons]
          unfold BTreeParentHdrAt BTreeParentIdxAt
          simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr, BTreeParentHdrsAt_nil,
            show lLen + 1 + 1 = lLen + 2 by omega, show lLen + 2 + 1 = lLen + 3 by omega,
            show lLen + 3 + 1 = lLen + 4 by omega, show lLen + 4 + 1 = lLen + 5 by omega]
          sep_perm

/-! ## 5. Main Raw-Slot `wpProgCall` Proof -/

private def bsrRawPre (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : List (BitVec 64) → SepProp
  | [a0, a1] =>
      ⌜a0 = ctxPtr ∧ a1 = BitVec.ofNat 64 count ∧
        1 ≤ count ∧ count ≤ rKeys.length ∧
        lKeys.length + count ≤ BTREE_CAPACITY ∧ rKeys.length ≤ BTREE_CAPACITY ∧
        (childH = 0 ∨ count ≤ 5) ∧
        leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
        sepK.length = 24 ∧ sepV.length = 32⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sepK ∗
      ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sepV ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
      (if childH = 0 then emp else
        ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
  | _ => ⌜False⌝

private def bsrRawPost (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _], [] =>
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rKeys.getD (count - 1) []) ∗
      ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rVals.getD (count - 1) []) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
        (bsrNewLeft lVals sepV rVals count) (bsrNewLeft lKeys sepK rKeys count)
        (lKeys.length + count) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
        (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) ∗
      (if childH = 0 then emp else
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lEdges rEdges count) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rEdges count) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) (rEdges.take count) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.drop count))
  | _, _ => ⌜False⌝

private theorem bsr_raw_wp {onExit : ProcessOutcome → Prop} (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) (args : List Val) :
    (mkV4GprSpec 0 2 0
        (bsrRawPre ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
          lVals lKeys rVals rKeys lEdges rEdges count)
        (bsrRawPost ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
          lVals lKeys rVals rKeys lEdges rEdges count)).pre args ⊢
      wpProgCall arm64V4Arch .erased bsrProg (bsrExt plCanon) cfg (fun o _ => onExit o)
        bsrSymSelf 0 args
        ((mkV4GprSpec 0 2 0
          (bsrRawPre ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
            lVals lKeys rVals rKeys lEdges rEdges count)
          (bsrRawPost ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
            lVals lKeys rVals rKeys lEdges rEdges count)).post args) := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons v0 rest0 =>
    cases v0 with
    | int w0 a0 =>
      cases w0 with
      | w64 =>
        cases rest0 with
        | nil => exact pure_elim False.elim
        | cons v1 rest1 =>
          cases v1 with
          | int w1 a1 =>
            cases w1 with
            | w64 =>
              cases rest1 with
              | cons _ _ => exact pure_elim False.elim
              | nil =>
                simp only [mkV4GprSpec]
                refine pure_sepConj_elim_left fun ⟨ha0, ha1, hC1, hCr, hLCap, hRCap, hChildOr,
                    hIdxLt, hCh64, hSepKLen, hSepVLen⟩ => ?_
                subst ha0; subst ha1
                unfold BTreeBalancingCtxHdrAt BTreeRawNodeSlotsAt
                simp only [btreeLayout24x32_valPtr, btreeLayout24x32_keyPtr, btreeLayout24x32_lenPtr,
                  btreeLayout24x32_leafPadOwn,
                  show btreeLayout24x32.keysOff = 0x168 from rfl,
                  show btreeLayout24x32.keySize = 24 from rfl,
                  show btreeLayout24x32.valsOff = 0 from rfl,
                  show btreeLayout24x32.valSize = 32 from rfl,
                  show btreeLayout24x32.nodeAlign = 8 from rfl,
                  show btreeLayout24x32.leafBytes = 632 from rfl]
                refine Entails.trans (by sep_perm :
                  _ ⊢ (⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 632 ≤ 2 ^ 64 ∧
                        lKeys.length ≤ BTREE_CAPACITY ∧ True ∧ AllLen 24 lKeys ∧
                        lVals.length = lKeys.length ∧ AllLen 32 lVals⌝ ∗
                      ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 632 ≤ 2 ^ 64 ∧
                        rKeys.length ≤ BTREE_CAPACITY ∧ True ∧ AllLen 24 rKeys ∧
                        rVals.length = rKeys.length ∧ AllLen 32 rVals⌝ ∗ _)) ?_
                refine pure_sepConj_elim_left fun ⟨hLNe, hLAl, hLLeaf, hLLenCap, _, hLKAll,
                    hLVLen, hLVAll⟩ => ?_
                refine pure_sepConj_elim_left fun ⟨hRNe, hRAl, hRLeaf, hRLenCap, _, hRKAll,
                    hRVLen, hRVAll⟩ => ?_
                have hLCap' : lKeys.length + count ≤ 11 := hLCap
                have hRCap' : rKeys.length ≤ 11 := hRCap
                prog_inline
                intro ab _
                prog_steps_block
                have hZextL : (BitVec.ofNat 16 lKeys.length).zeroExtend 64 =
                    BitVec.ofNat 64 lKeys.length := bv16_zext64_ofNat _ (by omega)
                rw [hZextL]
                have hSumL : BitVec.ofNat 64 count + BitVec.ofNat 64 lKeys.length =
                    BitVec.ofNat 64 (lKeys.length + count) := by
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
                rw [hSumL]
                prog_branch_false by
                  simp [BitVec.ule, BitVec.toNat_ofNat]; omega
                prog_steps_block
                have hZextR : (BitVec.ofNat 16 rKeys.length).zeroExtend 64 =
                    BitVec.ofNat 64 rKeys.length := bv16_zext64_ofNat _ (by omega)
                rw [hZextR]
                prog_branch_false by
                  simp [BitVec.ult, BitVec.toNat_ofNat]; omega
                have hSubR : BitVec.ofNat 64 rKeys.length - BitVec.ofNat 64 count =
                    BitVec.ofNat 64 (rKeys.length - count) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
                rw [hSubR]
                have hAllocEq :
                    midAllocaRes «IPM».instIpmLogicAtomSep btreeMap24x32BulkStealRight_l2.allocas ab =
                      (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160) := by
                  have hAL : btreeMap24x32BulkStealRight_l2.allocas = [{ size := 160, align := 16 }] := by
                    decide
                  rw [hAL]; dsimp [midAllocaRes, midAllocaResAux]; rw [sepConj_emp]
                rw [hAllocEq]
                simp only [Nat.zero_add, show BTREE_CAPACITY = 11 from rfl]
                have hIdx11 : leftEdgeIdx < 11 := hIdxLt
                -- Bundle extra ctx/pad/internal-edges atoms into `F` across `blk 2`
                refine Entails.trans (by sep_perm :
                  _ ⊢ ptsToU64 a0 .full parentPtr ∗
                    ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
                    ptsToU64 (a0 + 32#64) .full (BitVec.ofNat 64 childH) ∗
                    ptsToU64 (a0 + 48#64) .full (BitVec.ofNat 64 childH) ∗
                    ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full sepK ∗
                    ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full sepV ∗
                    ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
                    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) (24 * (11 - lKeys.length)) ∗
                    ptsTo (leftPtr + 0#64) .full lVals.flatten ∗
                    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) (32 * (11 - lKeys.length)) ∗
                    ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
                    ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
                    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
                    ptsTo (rightPtr + 0#64) .full rVals.flatten ∗
                    ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
                    ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
                    ptsToUninit (ab 0) 160 ∗
                    (ptsToU64 (a0 + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
                     ptsToU64 (a0 + 24#64) .full leftPtr ∗
                     ptsToU64 (a0 + 40#64) .full rightPtr ∗
                     ptsToUninit (leftPtr + 628#64) 4 ∗
                     ptsToUninit (rightPtr + 628#64) 4 ∗
                     ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
                     (if childH = 0 then emp else
                       ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
                       BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
                       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
                       BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) ∗
                     ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 632 ≤ 2 ^ 64 ∧
                       lKeys.length ≤ 11 ∧ True ∧ AllLen 24 lKeys ∧
                       lVals.length = lKeys.length ∧ AllLen 32 lVals⌝ ∗
                     ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 632 ≤ 2 ^ 64 ∧
                       rKeys.length ≤ 11 ∧ True ∧ AllLen 24 rKeys ∧
                       rVals.length = rKeys.length ∧ AllLen 32 rVals⌝)) ?_
                refine bsr_blk2_wp plCanon cfg ab a0 parentPtr leftPtr rightPtr
                  leftEdgeIdx childH count sepK sepV lVals lKeys rVals rKeys
                  hC1 hCr hLCap' hRCap' hIdx11 hSepKLen hSepVLen hLLeaf hRLeaf
                  hLKAll hLVLen hLVAll hRKAll hRVLen hRVAll _ _ _ ?_
                -- Now at `blk 3`: branch on `childH = 0` (leaf vs internal)
                have hNLKLen : (bsrNewLeft lKeys sepK rKeys count).length = lKeys.length + count := by
                  simp only [bsrNewLeft, List.length_append, List.length_cons,
                    List.length_take_of_le (by omega : count - 1 ≤ rKeys.length)]; omega
                have hNLVLen : (bsrNewLeft lVals sepV rVals count).length = lKeys.length + count := by
                  simp only [bsrNewLeft, List.length_append, List.length_cons,
                    List.length_take_of_le (by omega : count - 1 ≤ rVals.length)]; omega
                have hNRKLen : (bsrNewRight rKeys count).length = rKeys.length - count := by
                  simp only [bsrNewRight, List.length_drop]
                have hNRVLen : (bsrNewRight rVals count).length = rKeys.length - count := by
                  simp only [bsrNewRight, List.length_drop]; omega
                have hNLKAll : AllLen 24 (bsrNewLeft lKeys sepK rKeys count) := by
                  intro x hx
                  simp only [bsrNewLeft, List.mem_append, List.mem_cons] at hx
                  rcases hx with hx | rfl | hx
                  · exact hLKAll x hx
                  · exact hSepKLen
                  · exact allLen_take hRKAll _ x hx
                have hNLVAll : AllLen 32 (bsrNewLeft lVals sepV rVals count) := by
                  intro x hx
                  simp only [bsrNewLeft, List.mem_append, List.mem_cons] at hx
                  rcases hx with hx | rfl | hx
                  · exact hLVAll x hx
                  · exact hSepVLen
                  · exact allLen_take hRVAll _ x hx
                have hNRKAll : AllLen 24 (bsrNewRight rKeys count) := allLen_drop hRKAll _
                have hNRVAll : AllLen 32 (bsrNewRight rVals count) := allLen_drop hRVAll _
                -- Package postcondition helper for the common leaf/node portion
                have hPackNodes :
                    (ptsToU64 a0 .full parentPtr ∗
                     ptsToU64 (a0 + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
                     ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
                     ptsToU64 (a0 + 24#64) .full leftPtr ∗
                     ptsToU64 (a0 + 32#64) .full (BitVec.ofNat 64 childH) ∗
                     ptsToU64 (a0 + 40#64) .full rightPtr ∗
                     ptsToU64 (a0 + 48#64) .full (BitVec.ofNat 64 childH) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) ∗
                     ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
                       (24 * (11 - (lKeys.length + count))) ∗
                     ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
                       (32 * (11 - (lKeys.length + count))) ∗
                     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
                     ptsToUninit (leftPtr + 628#64) 4 ∗
                     ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
                       (24 * (11 - (rKeys.length - count))) ∗
                     ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
                       (32 * (11 - (rKeys.length - count))) ∗
                     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
                     ptsToUninit (rightPtr + 628#64) 4 ∗
                     ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
                     ptsToUninit (ab 0) 160) ⊢
                    (midAllocaRes «IPM».instIpmLogicAtomSep btreeMap24x32BulkStealRight_l2.allocas ab ∗
                     BTreeBalancingCtxHdrAt a0 parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                     ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rKeys.getD (count - 1) []) ∗
                     ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rVals.getD (count - 1) []) ∗
                     BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
                       (bsrNewLeft lVals sepV rVals count) (bsrNewLeft lKeys sepK rKeys count)
                       (lKeys.length + count) ∗
                     BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
                       (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count)) := by
                  rw [hAllocEq]
                  have hPackL :
                      (ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
                       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
                         (24 * (11 - (lKeys.length + count))) ∗
                       ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
                       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
                         (32 * (11 - (lKeys.length + count))) ∗
                       ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
                       ptsToUninit (leftPtr + 628#64) 4) ⊢
                      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
                        (bsrNewLeft lVals sepV rVals count) (bsrNewLeft lKeys sepK rKeys count)
                        (lKeys.length + count) := by
                    unfold BTreeRawNodeSlotsAt
                    simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, Nat.zero_add,
                      show btreeLayout24x32.keysOff = 0x168 from rfl,
                      show btreeLayout24x32.keySize = 24 from rfl,
                      show btreeLayout24x32.valsOff = 0 from rfl,
                      show btreeLayout24x32.valSize = 32 from rfl,
                      show btreeLayout24x32.nodeAlign = 8 from rfl,
                      show btreeLayout24x32.leafBytes = 632 from rfl,
                      show BTREE_CAPACITY = 11 from rfl, hNLKLen]
                    exact pure_sepConj_intro_left
                      ⟨hLNe, hLAl, hLLeaf, by omega, trivial, hNLKAll, by omega, hNLVAll⟩ Entails.rfl
                  have hPackR :
                      (ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
                       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
                         (24 * (11 - (rKeys.length - count))) ∗
                       ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
                       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
                         (32 * (11 - (rKeys.length - count))) ∗
                       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
                       ptsToUninit (rightPtr + 628#64) 4) ⊢
                      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
                        (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) := by
                    unfold BTreeRawNodeSlotsAt
                    simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, Nat.zero_add,
                      show btreeLayout24x32.keysOff = 0x168 from rfl,
                      show btreeLayout24x32.keySize = 24 from rfl,
                      show btreeLayout24x32.valsOff = 0 from rfl,
                      show btreeLayout24x32.valSize = 32 from rfl,
                      show btreeLayout24x32.nodeAlign = 8 from rfl,
                      show btreeLayout24x32.leafBytes = 632 from rfl,
                      show BTREE_CAPACITY = 11 from rfl, hNRKLen]
                    exact pure_sepConj_intro_left
                      ⟨hRNe, hRAl, hRLeaf, by omega, trivial, hNRKAll, by omega, hNRVAll⟩ Entails.rfl
                  unfold BTreeBalancingCtxHdrAt
                  simp only [btreeLayout24x32_valPtr, btreeLayout24x32_keyPtr]
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
                       (24 * (11 - (lKeys.length + count))) ∗
                     ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
                       (32 * (11 - (lKeys.length + count))) ∗
                     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
                     ptsToUninit (leftPtr + 628#64) 4) ∗
                    (ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
                       (24 * (11 - (rKeys.length - count))) ∗
                     ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
                       (32 * (11 - (rKeys.length - count))) ∗
                     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
                     ptsToUninit (rightPtr + 628#64) 4) ∗ _) ?_
                  refine Entails.trans (sepConj_mono hPackL (sepConj_mono hPackR Entails.rfl)) ?_
                  sep_perm
                by_cases hCh : childH = 0
                · -- Leaf path: `blk 3 -> blk 13 -> blk 14`
                  prog_enter
                  prog_steps_block
                  prog_branch_true by simp [hCh]
                  prog_enter
                  prog_steps_block
                  prog_branch_false by simp [hCh]
                  prog_enter
                  prog_steps_block
                  refine Entails.trans ?_ (bupd_intro _)
                  dsimp only [matchGprList, bsrRawPost]
                  simp only [hCh, ite_true]
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsToU64 a0 .full parentPtr ∗
                     ptsToU64 (a0 + 8#64) .full (BitVec.ofNat 64 (0 + 1)) ∗
                     ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
                     ptsToU64 (a0 + 24#64) .full leftPtr ∗
                     ptsToU64 (a0 + 32#64) .full (BitVec.ofNat 64 0) ∗
                     ptsToU64 (a0 + 40#64) .full rightPtr ∗
                     ptsToU64 (a0 + 48#64) .full (BitVec.ofNat 64 0) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) ∗
                     ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
                       (24 * (11 - (lKeys.length + count))) ∗
                     ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
                       (32 * (11 - (lKeys.length + count))) ∗
                     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
                     ptsToUninit (leftPtr + 628#64) 4 ∗
                     ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
                       (24 * (11 - (rKeys.length - count))) ∗
                     ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
                       (32 * (11 - (rKeys.length - count))) ∗
                     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
                     ptsToUninit (rightPtr + 628#64) 4 ∗
                     ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
                     ptsToUninit (ab 0) 160) ∗ _) ?_
                  refine Entails.trans (sepConj_elim_left _ _) ?_
                  refine Entails.trans (by simpa only [hCh] using hPackNodes) ?_
                  rw [hAllocEq]; sep_perm
                · -- Internal path: `blk 3 -> blk 4 -> blk 5`
                  have hChNe0 : (BitVec.ofNat 64 childH == 0#64) = false := by
                    simp only [beq_eq_false_iff_ne, ne_eq]
                    intro hEq
                    have hT := congrArg BitVec.toNat hEq
                    simp only [BitVec.toNat_ofNat] at hT
                    rw [Nat.mod_eq_of_lt (by omega : childH < 2 ^ 64)] at hT
                    exact hCh hT
                  prog_enter
                  prog_steps_block
                  prog_branch_false by exact hChNe0
                  prog_enter
                  prog_steps_block
                  prog_branch_false by exact hChNe0
                  have hC5 : count ≤ 5 := hChildOr.resolve_left hCh
                  simp only [ite_eq_right hCh]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗ _) ?_
                  refine pure_sepConj_elim_left fun ⟨hLELen, hRELen⟩ => ?_
                  refine Entails.trans (by sep_perm : _ ⊢
                    BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
                    BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
                    BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗ _) ?_
                  refine bsr_internal_blk5_wp plCanon cfg ab leftPtr rightPtr lKeys.length rKeys.length count
                    lEdges rEdges hC1 hC5 hCr hLCap' hRCap' hLELen hRELen _ _ _ ?_
                  refine Entails.trans ?_ (bupd_intro _)
                  dsimp only [matchGprList, bsrRawPost]
                  simp only [ite_eq_right hCh]
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsToU64 a0 .full parentPtr ∗
                     ptsToU64 (a0 + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
                     ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
                     ptsToU64 (a0 + 24#64) .full leftPtr ∗
                     ptsToU64 (a0 + 32#64) .full (BitVec.ofNat 64 childH) ∗
                     ptsToU64 (a0 + 40#64) .full rightPtr ∗
                     ptsToU64 (a0 + 48#64) .full (BitVec.ofNat 64 childH) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (rKeys.getD (count - 1) []) ∗
                     ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (rVals.getD (count - 1) []) ∗
                     ptsTo (leftPtr + 0x168#64) .full (bsrNewLeft lKeys sepK rKeys count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + count)))
                       (24 * (11 - (lKeys.length + count))) ∗
                     ptsTo (leftPtr + 0#64) .full (bsrNewLeft lVals sepV rVals count).flatten ∗
                     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + count)))
                       (32 * (11 - (lKeys.length + count))) ∗
                     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + count)) ∗
                     ptsToUninit (leftPtr + 628#64) 4 ∗
                     ptsTo (rightPtr + 0x168#64) .full (bsrNewRight rKeys count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length - count)))
                       (24 * (11 - (rKeys.length - count))) ∗
                     ptsTo (rightPtr + 0#64) .full (bsrNewRight rVals count).flatten ∗
                     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length - count)))
                       (32 * (11 - (rKeys.length - count))) ∗
                     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length - count)) ∗
                     ptsToUninit (rightPtr + 628#64) 4 ∗
                     ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
                     ptsToUninit (ab 0) 160) ∗
                    (BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lEdges rEdges count) ∗
                     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rEdges count) ∗
                     BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) (rEdges.take count) ∗
                     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.drop count)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono hPackNodes (sepConj_elim_left _ _)) ?_
                  rw [hAllocEq]; sep_perm
            | _ => exact pure_elim False.elim
          | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

/-! ## 6. Public Raw-Slot & High-Level KV-Node Machine Theorems -/

private theorem bsr_raw_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hvenCanon : ctx ⊢ AtomVeneersLoaded btreeMap24x32BulkStealRightCanonAtom
      (pullPlacementBTree pl btreeMap24x32BulkStealRightCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) := by
  let plCanon := pullPlacementBTree pl btreeMap24x32BulkStealRightCanonAtom atom targets.symMap
  have hcodeCanon : ctx ⊢ CodeAtomLoaded btreeMap24x32BulkStealRightCanonAtom plCanon :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32BulkStealRightAtom hmatch)
  have hmemmove_addr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    have h1 := pullPlacementBTree_symAddr_live pl btreeMap24x32BulkStealRightCanonAtom atom
      targets.symMap btreeSymMemmove (by decide)
    simpa [plCanon, BTreeMemTargets.symMap, btreeSymMemmove] using h1.trans (by
      simpa [BTreeMemTargets.symMap, btreeSymMemmove] using hmemmove_tgt)
  have hmemcpy_addr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    have h1 := pullPlacementBTree_symAddr_live pl btreeMap24x32BulkStealRightCanonAtom atom
      targets.symMap btreeSymMemcpy (by decide)
    simpa [plCanon, BTreeMemTargets.symMap, btreeSymMemmove, btreeSymMemcpy] using h1.trans (by
      simpa [BTreeMemTargets.symMap, btreeSymMemmove, btreeSymMemcpy] using hmemcpy_tgt)
  have hExt : Arm64ExtSound onExit ctx (bsrExt plCanon) bsrStackOf .sysv :=
    bsrExtSound memOps hmem_ctx hmemmove_addr hmemcpy_addr
  have hLinked : Arm64ProgLinked onExit ctx bsrProg (bsrExt plCanon) bsrStackOf .sysv :=
    bsrProgLinked hExt hcodeCanon hvenCanon
  have hOk := abiCallOk_of_wpProgCall_noTpidr
    (sym := bsrSymSelf) (ccId := 0) (cc := aapcs64CallConv 2 0 0 0 false)
    (sig := CallSig.c 2 0 256) (tp := 0#64)
    (spec := mkV4GprSpec 0 2 0
      (bsrRawPre ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count)
      (bsrRawPost ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count))
    hLinked
    (by simp [bsrExt, Arm64EnvCtx.empty]; decide)
    rfl
    (bsr_raw_wp plCanon { tlsBase := 0#64 } ctxPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)
  have hAddr : (bsrExt plCanon).symAddr bsrSymSelf = pl.atomAddr atom.id := by
    simp only [bsrExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, bsrSymAddr, plCanon]
    exact pullPlacementBTree_atomAddr_self pl btreeMap24x32BulkStealRightCanonAtom atom targets.symMap
  rw [hAddr] at hOk
  refine AbiCallOk.conseq (Nat.le_refl 256) ?_ ?_ hOk
  · intro rb
    exact Entails.rfl
  · intro rb rb'
    exact Entails.rfl

public section

/-- Raw-slot `AbiCallOk` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`
    with veneer support. -/
theorem btreeMap24x32_bulk_steal_right_raw_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  bsr_raw_core memOps targets atom hmatch hcode
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeMap24x32BulkStealRightAtom hmatch))
    hmem_ctx hmemmove_tgt hmemcpy_tgt
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
    lVals lKeys rVals rKeys lEdges rEdges count

/-- Raw-slot `AbiCallOk` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`
    when no linker veneers are present. -/
theorem btreeMap24x32_bulk_steal_right_raw_atom_ok_no_veneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  bsr_raw_core memOps targets atom hmatch hcode
    (atomVeneersLoaded_of_isBTreeMap24x32BulkStealRight_no_veneers ctx hven)
    hmem_ctx hmemmove_tgt hmemcpy_tgt
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
    lVals lKeys rVals rKeys lEdges rEdges count

/-- Raw-slot V2 `FnSpecAt` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`. -/
theorem btreeMap24x32_bulk_steal_right_raw_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32BulkStealRightRawCallSpec ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.c 2 0 256)
    (btreeMap24x32_bulk_steal_right_raw_atom_ok memOps targets atom hmatch hcode hven
      hmem_ctx hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)

/-- High-level KV-node `AbiCallOk` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`
    with veneer support. -/
theorem btreeMap24x32_bulk_steal_right_atom_ok {K V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V) (left right : BTreeNode K V) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealRightSpec block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeMap24x32BulkStealRight_kv_of_raw block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count fun sepK sepV lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_bulk_steal_right_raw_atom_ok memOps targets atom hmatch hcode hven
        hmem_ctx hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count

/-- High-level KV-node `AbiCallOk` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`
    when no linker veneers are present. -/
theorem btreeMap24x32_bulk_steal_right_atom_ok_no_veneers {K V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V) (left right : BTreeNode K V) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealRightSpec block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeMap24x32BulkStealRight_kv_of_raw block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count fun sepK sepV lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_bulk_steal_right_raw_atom_ok_no_veneers memOps targets atom hmatch hcode hven
        hmem_ctx hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count

/-- High-level KV-node V2 `FnSpecAt` machine theorem for `BTreeMap` 24×32 `bulk_steal_right`. -/
theorem btreeMap24x32_bulk_steal_right_fnSpecAt {K V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealRightAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V) (left right : BTreeNode K V) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32BulkStealRightCallSpec block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.c 2 0 256)
    (btreeMap24x32_bulk_steal_right_atom_ok memOps targets atom hmatch hcode hven
      hmem_ctx hmemmove_tgt hmemcpy_tgt block keyHeap valHeap ctxPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr sep left right count)

end

end VerifiedLibraries.RustStd.BTreeMap
