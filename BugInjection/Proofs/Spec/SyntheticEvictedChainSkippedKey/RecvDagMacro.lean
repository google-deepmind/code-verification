/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagDefs
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagTree

/-!
# Elaboration-Time Constructor Macros for Receive-DAG Tables

Elaborates compact base64/CSV string-chunk encodings directly into constructor-form `BinTree`
`Expr` trees with zero kernel reduction overhead: `dag_shard_tree`, `nat_list_tree`, and
`b64_nat_tree`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagMacro

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (BinTree)

section ElabHelpers
open Lean (Expr mkApp mkApp2 mkApp3 mkApp4 mkApp5 mkConst mkNatLit)

private meta def bv8Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private meta def hwBytesTy : Expr := mkApp (mkConst ``List [0]) bv8Ty
private meta def dagOpTy : Expr := mkConst ``DagOp
private meta def leafTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) dagOpTy hwBytesTy
private meta def natTy : Expr := mkConst ``Nat
private meta def listNatTy : Expr := mkApp (mkConst ``List [0]) natTy

private meta def mkBV (w v : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit v)

private meta def mkU8 (v : Nat) : Expr :=
  mkApp (mkConst ``UInt8.ofBitVec) (mkBV 8 v)

private meta def mkU32 (v : Nat) : Expr :=
  mkApp (mkConst ``UInt32.ofBitVec) (mkBV 32 v)

private meta def b64Val (b : UInt8) : Nat :=
  let c := b.toNat
  if 65 ≤ c && c ≤ 90 then c - 65
  else if 97 ≤ c && c ≤ 122 then c - 97 + 26
  else if 48 ≤ c && c ≤ 57 then c - 48 + 52
  else if c == 43 then 62
  else 63

private meta def decodeB64Slice (arr : ByteArray) (lo hi : Nat) : Array UInt8 := Id.run do
  let mut out : Array UInt8 := #[]
  let mut i := lo
  while i + 4 ≤ hi do
    let a := b64Val (arr.get! i)
    let b := b64Val (arr.get! (i + 1))
    let c := b64Val (arr.get! (i + 2))
    let d := b64Val (arr.get! (i + 3))
    out := out.push ((a <<< 2) ||| (b >>> 4)).toUInt8
    out := out.push (((b &&& 15) <<< 4) ||| (c >>> 2)).toUInt8
    out := out.push (((c &&& 3) <<< 6) ||| d).toUInt8
    i := i + 4
  let rem := hi - i
  if rem == 2 then
    let a := b64Val (arr.get! i)
    let b := b64Val (arr.get! (i + 1))
    out := out.push ((a <<< 2) ||| (b >>> 4)).toUInt8
  else if rem == 3 then
    let a := b64Val (arr.get! i)
    let b := b64Val (arr.get! (i + 1))
    let c := b64Val (arr.get! (i + 2))
    out := out.push ((a <<< 2) ||| (b >>> 4)).toUInt8
    out := out.push (((b &&& 15) <<< 4) ||| (c >>> 2)).toUInt8
  return out

private meta def wmk2Suf : Array UInt8 :=
  #[0x57,0x68,0x69,0x73,0x70,0x65,0x72,0x4d,0x65,0x73,0x73,0x61,0x67,0x65,0x4b,0x65,0x79,0x73,0x02]

private meta def wmk3Suf : Array UInt8 :=
  #[0x57,0x68,0x69,0x73,0x70,0x65,0x72,0x4d,0x65,0x73,0x73,0x61,0x67,0x65,0x4b,0x65,0x79,0x73,0x03]

private meta def wrat2Suf : Array UInt8 :=
  #[0x57,0x68,0x69,0x73,0x70,0x65,0x72,0x52,0x61,0x74,0x63,0x68,0x65,0x74,0x02]

private meta def mkHwBytesExpr (bs : Array UInt8) : Expr := Id.run do
  let nilE := mkApp (mkConst ``List.nil [0]) bv8Ty
  let consC := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut acc := nilE
  let n := bs.size
  for k in [0:n] do
    let b := bs[n - 1 - k]!
    acc := mkApp2 consC (mkBV 8 b.toNat) acc
  return acc

private meta def decodeTaggedB64Expr (arr : ByteArray) (lo hi : Nat) : Expr := Id.run do
  if lo >= hi then
    return mkApp (mkConst ``List.nil [0]) bv8Ty
  let first := arr.get! lo
  if first == '!'.toNat.toUInt8 then
    return mkHwBytesExpr (decodeB64Slice arr (lo + 1) hi ++ wmk2Suf)
  else if first == '@'.toNat.toUInt8 then
    return mkHwBytesExpr (decodeB64Slice arr (lo + 1) hi ++ wmk3Suf)
  else if first == '#'.toNat.toUInt8 then
    return mkHwBytesExpr (decodeB64Slice arr (lo + 1) hi ++ wrat2Suf)
  else
    return mkHwBytesExpr (decodeB64Slice arr lo hi)

private meta def parseNatUntil (arr : ByteArray) (pos : Nat) : Nat × Nat := Id.run do
  let mut i := pos
  let mut acc : Nat := 0
  while i < arr.size do
    let b := arr.get! i
    if 48 ≤ b.toNat && b.toNat ≤ 57 then
      acc := acc * 10 + (b.toNat - 48)
      i := i + 1
    else
      break
  return (acc, i)

private meta def findByte (arr : ByteArray) (pos : Nat) (target : UInt8) : Nat := Id.run do
  let mut i := pos
  while i < arr.size && arr.get! i != target do
    i := i + 1
  return i

private meta def buildBinTree (ty : Expr) (arr : Array Expr) : Nat → Nat → Nat → Expr
  | 0, idx, _ =>
    if h : idx < arr.size then mkApp2 (mkConst ``BinTree.leaf) ty arr[idx]
    else mkApp (mkConst ``BinTree.empty) ty
  | d + 1, idx, step =>
    if idx >= arr.size then mkApp (mkConst ``BinTree.empty) ty
    else
      let lo := buildBinTree ty arr d idx (step * 2)
      let hi := buildBinTree ty arr d (idx + step) (step * 2)
      let emptyE := mkApp (mkConst ``BinTree.empty) ty
      if lo == emptyE && hi == emptyE then emptyE
      else mkApp3 (mkConst ``BinTree.branch) ty lo hi

private meta def mkOpExpr (arr : ByteArray) (tag : Char) (i colPos : Nat) (bsRef : Expr) : Expr :=
  if tag == 'L' then
    mkApp (mkConst ``DagOp.lit) bsRef
  else if tag == 'R' then
    let (ts, p1) := parseNatUntil arr i
    let (sz, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.rand) (mkNatLit ts) (mkNatLit sz)
  else if tag == 'C' then
    let (l, p1) := parseNatUntil arr i
    let (r, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.concat) (mkNatLit l) (mkNatLit r)
  else if tag == 'P' then
    let (s, _) := parseNatUntil arr i
    mkApp (mkConst ``DagOp.dhPk) (mkNatLit s)
  else if tag == 'D' then
    let (pk, p1) := parseNatUntil arr i
    let (sk, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.dh) (mkNatLit pk) (mkNatLit sk)
  else if tag == 'K' then
    let (a, p1) := parseNatUntil arr i
    let (b, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.kdf) (mkNatLit a) (mkNatLit b)
  else if tag == 'T' then
    let (a, _) := parseNatUntil arr i
    mkApp (mkConst ``DagOp.trunc8) (mkNatLit a)
  else if tag == 'E' then
    let (p, p1) := parseNatUntil arr i
    let (e, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.kemEncap) (mkNatLit p) (mkNatLit e)
  else if tag == 'M' then
    let (p, p1) := parseNatUntil arr i
    let (e, _) := parseNatUntil arr (p1 + 1)
    mkApp2 (mkConst ``DagOp.kemSS) (mkNatLit p) (mkNatLit e)
  else if tag == 'S' then
    let (k, p1) := parseNatUntil arr i
    let (iv, p2) := parseNatUntil arr (p1 + 1)
    let (ptTs, p3) := parseNatUntil arr (p2 + 1)
    let ptBs := decodeTaggedB64Expr arr (p3 + 1) colPos
    mkApp4 (mkConst ``DagOp.symEncPt) (mkNatLit k) (mkNatLit iv) (mkNatLit ptTs) ptBs
  else
    let (ver, p1) := parseNatUntil arr i
    let (rk, p2) := parseNatUntil arr (p1 + 1)
    let (cnt, p3) := parseNatUntil arr (p2 + 1)
    let (prev, p4) := parseNatUntil arr (p3 + 1)
    let (ct, p5) := parseNatUntil arr (p4 + 1)
    let (pq, p6) := parseNatUntil arr (p5 + 1)
    let addrBs := decodeTaggedB64Expr arr (p6 + 1) colPos
    Lean.mkAppN (mkConst ``DagOp.trWire)
      #[mkU8 ver, mkNatLit rk, mkU32 cnt, mkU32 prev, mkNatLit ct, mkNatLit pq, addrBs]

private meta def parseDagShardExpr (depth : Nat) (arr : ByteArray) : Expr := Id.run do
  let mut items : Array Expr := #[]
  let mut i := 0
  let semi := ';'.toNat.toUInt8
  let colon := ':'.toNat.toUInt8
  while i < arr.size do
    let tag := Char.ofNat (arr.get! i).toNat
    i := i + 1
    let colPos := findByte arr i colon
    let endPos := findByte arr (colPos + 1) semi
    let bsExpr := decodeTaggedB64Expr arr (colPos + 1) endPos
    let opExpr := mkOpExpr arr tag i colPos bsExpr
    items := items.push (mkApp4 (mkConst ``Prod.mk [0, 0]) dagOpTy hwBytesTy opExpr bsExpr)
    i := endPos + 1
  return buildBinTree leafTy items depth 0 1

private meta def parseDagRecords (arr : ByteArray) : Array (Char × Nat × Nat × Expr) := Id.run do
  let mut recs : Array (Char × Nat × Nat × Expr) := #[]
  let mut i := 0
  let semi := ';'.toNat.toUInt8
  let colon := ':'.toNat.toUInt8
  while i < arr.size do
    let tag := Char.ofNat (arr.get! i).toNat
    i := i + 1
    let colPos := findByte arr i colon
    let endPos := findByte arr (colPos + 1) semi
    let bsExpr := decodeTaggedB64Expr arr (colPos + 1) endPos
    recs := recs.push (tag, i, colPos, bsExpr)
    i := endPos + 1
  return recs

private meta def parseNatListTreeExpr (depth : Nat) (arr : ByteArray) : Expr := Id.run do
  let mut items : Array Expr := #[]
  let mut i := 0
  let semi := ';'.toNat.toUInt8
  let nilE := mkApp (mkConst ``List.nil [0]) natTy
  let consC := mkApp (mkConst ``List.cons [0]) natTy
  while i < arr.size do
    let endPos := findByte arr i semi
    let mut nums : Array Nat := #[]
    let mut p := i
    while p < endPos do
      let (v, p') := parseNatUntil arr p
      nums := nums.push v
      p := if p' < endPos then p' + 1 else p'
    let mut lst := nilE
    let n := nums.size
    for k in [0:n] do
      lst := mkApp2 consC (mkNatLit nums[n - 1 - k]!) lst
    items := items.push lst
    i := endPos + 1
  return buildBinTree listNatTy items depth 0 1

private meta def parseB64NatTreeExpr (depth : Nat) (arr : ByteArray) : Expr := Id.run do
  let mut items : Array Expr := #[]
  let n := arr.size / 2
  for k in [0:n] do
    let hi := b64Val (arr.get! (2 * k))
    let lo := b64Val (arr.get! (2 * k + 1))
    items := items.push (mkNatLit (hi * 64 + lo))
  return buildBinTree natTy items depth 0 1

private meta partial def mkCertRangeTree (transConst : Lean.Name) (step : Nat) (lo hi : Nat) : Expr :=
  if hi - lo ≤ step then
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  else
    let mid := lo + (hi - lo) / 2
    let h1 := mkCertRangeTree transConst step lo mid
    let h2 := mkCertRangeTree transConst step mid hi
    let leProof := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit lo) (mkNatLit mid)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    let leProof2 := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit mid) (mkNatLit hi)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    Lean.mkAppN (mkConst transConst) #[mkNatLit lo, mkNatLit mid, mkNatLit hi, h1, h2, leProof, leProof2]

end ElabHelpers

scoped elab "cert_range_ok " transId:ident lo:num hi:num step:num : tactic => do
  let transName ← Lean.resolveGlobalConstNoOverload transId
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (mkCertRangeTree transName step.getNat lo.getNat hi.getNat)
  Lean.Elab.Tactic.replaceMainGoal []

scoped elab "def_dag_shard " outId:ident " [" chunks:str,* "]" : command => do
  let mut full := ""
  for c in chunks.getElems do
    full := full ++ c.getString
  let arr := full.toByteArray
  let recs := parseDagRecords arr
  Lean.Elab.Command.liftTermElabM do
    let ns ← Lean.getCurrNamespace
    let treeTy := Lean.mkApp (Lean.mkConst ``BinTree) leafTy
    Lean.withExporting (isExporting := true) do
      let mut leaves : Array Lean.Expr := Array.mkEmpty recs.size
      for k in [0:recs.size] do
        let (tag, i, colPos, bsExpr) := recs[k]!
        let bName := ns ++ Lean.Name.mkSimple s!"b_{k}"
        Lean.addAndCompile (.defnDecl (Lean.mkDefinitionValEx bName [] hwBytesTy bsExpr
          (.regular 0) .safe [bName]))
        let bsRef := Lean.mkConst bName
        let opExpr := mkOpExpr arr tag i colPos bsRef
        leaves := leaves.push (Lean.mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) dagOpTy hwBytesTy opExpr bsRef)
      -- Split into 8 depth-8 subtrees (210 leaves each), matching low-bit order
      let mut subRefs : Array Lean.Expr := #[]
      for m in [0:8] do
        let mut slice : Array Lean.Expr := #[]
        let mut idx := m
        while idx < leaves.size do
          slice := slice.push leaves[idx]!
          idx := idx + 8
        let subExpr := buildBinTree leafTy slice 8 0 1
        let subName := ns ++ Lean.Name.mkSimple s!"sub_{m}"
        Lean.addAndCompile (.defnDecl (Lean.mkDefinitionValEx subName [] treeTy subExpr
          (.regular 0) .safe [subName]))
        subRefs := subRefs.push (Lean.mkConst subName)
      let br (l r : Lean.Expr) := Lean.mkApp3 (Lean.mkConst ``BinTree.branch) leafTy l r
      let topExpr :=
        br (br (br subRefs[0]! subRefs[4]!) (br subRefs[2]! subRefs[6]!))
           (br (br subRefs[1]! subRefs[5]!) (br subRefs[3]! subRefs[7]!))
      let outName := ns ++ outId.getId
      Lean.addAndCompile (.defnDecl (Lean.mkDefinitionValEx outName [] treeTy topExpr
        (.regular 0) .safe [outName]))

scoped elab "dag_shard_tree " d:num " [" chunks:str,* "]" : term => do
  let mut full := ""
  for c in chunks.getElems do
    full := full ++ c.getString
  return parseDagShardExpr d.getNat full.toByteArray

scoped elab "nat_list_tree " d:num " [" chunks:str,* "]" : term => do
  let mut full := ""
  for c in chunks.getElems do
    full := full ++ c.getString
  return parseNatListTreeExpr d.getNat full.toByteArray

scoped elab "b64_nat_tree " d:num " [" chunks:str,* "]" : term => do
  let mut full := ""
  for c in chunks.getElems do
    full := full ++ c.getString
  return parseB64NatTreeExpr d.getNat full.toByteArray

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagMacro
