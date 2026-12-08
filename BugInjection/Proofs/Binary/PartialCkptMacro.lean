/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public meta import BugInjection.Proofs.Spec.CliExec.PartialFastState

/-!
# Elaboration-Time Constructor Macros for Partial Checkpoint Tag Trees

Elaborates compact string-chunk encodings directly into constructor-form `Expr` trees for
`PartialFastState` sparse provenance overlays with zero kernel reduction overhead:
`ckpt_gpr_tags`, `ckpt_vreg_tags`, and `ckpt_mem_tags`.

This module is 100% spec-free (imports only `Lean`, `RadixMemAux`, and `PartialFastState`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PartialCkptMacro

open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (ByteTag ByteTag8 LineTag RegTag VRegTag)

section ElabHelpers
open Lean (Expr TSyntax mkApp mkApp2 mkApp3 mkApp8 mkConst mkNatLit)

private meta def mkBV64Expr (val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit val)

private meta def parseNatSemi (arr : ByteArray) (pos : Nat) : Nat × Nat := Id.run do
  let mut i := pos
  let mut acc : Nat := 0
  while i < arr.size do
    let b := arr.get! i
    i := i + 1
    if b == ';'.toNat.toUInt8 then
      break
    acc := acc * 10 + (b.toNat - '0'.toNat)
  return (acc, i)

private meta def byteTagTyExpr : Expr := mkConst ``ByteTag
private meta def regTagTyExpr : Expr := mkConst ``RegTag
private meta def vregTagTyExpr : Expr := mkConst ``VRegTag
private meta def lineTagTyExpr : Expr := mkConst ``LineTag

private meta def byteTagConcExpr : Expr := mkConst ``ByteTag.conc
private meta def byteTagUnknownExpr : Expr := mkConst ``ByteTag.unknown

private meta def parseByteTagExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'C' then
    (byteTagConcExpr, pos + 1)
  else if tag == 'U' then
    (byteTagUnknownExpr, pos + 1)
  else
    -- 'R' + id; + idx; + off;
    let (id, p1) := parseNatSemi arr (pos + 1)
    let (idx, p2) := parseNatSemi arr p1
    let (off, p3) := parseNatSemi arr p2
    (mkApp3 (mkConst ``ByteTag.relByte) (mkNatLit id) (mkNatLit idx) (mkBV64Expr off), p3)

private meta def mkByteTag8Ctor (b0 b1 b2 b3 b4 b5 b6 b7 : Expr) : Expr :=
  mkApp8 (mkConst ``ByteTag8.mk) b0 b1 b2 b3 b4 b5 b6 b7

private meta def parseByteTag8Expr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'A' then
    let c := byteTagConcExpr
    (mkByteTag8Ctor c c c c c c c c, pos + 1)
  else if tag == 'X' then
    let u := byteTagUnknownExpr
    (mkByteTag8Ctor u u u u u u u u, pos + 1)
  else if tag == 'P' then
    let (id, p1) := parseNatSemi arr (pos + 1)
    let (off, p2) := parseNatSemi arr p1
    let idE := mkNatLit id
    let offE := mkBV64Expr off
    let rb (j : Nat) : Expr := mkApp3 (mkConst ``ByteTag.relByte) idE (mkNatLit j) offE
    (mkByteTag8Ctor (rb 0) (rb 1) (rb 2) (rb 3) (rb 4) (rb 5) (rb 6) (rb 7), p2)
  else
    -- '8' + 8 ByteTag encodings
    let (b0, p1) := parseByteTagExpr arr (pos + 1)
    let (b1, p2) := parseByteTagExpr arr p1
    let (b2, p3) := parseByteTagExpr arr p2
    let (b3, p4) := parseByteTagExpr arr p3
    let (b4, p5) := parseByteTagExpr arr p4
    let (b5, p6) := parseByteTagExpr arr p5
    let (b6, p7) := parseByteTagExpr arr p6
    let (b7, p8) := parseByteTagExpr arr p7
    (mkByteTag8Ctor b0 b1 b2 b3 b4 b5 b6 b7, p8)

private meta def parseRegTagExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'C' then
    (mkConst ``RegTag.conc, pos + 1)
  else if tag == 'U' then
    (mkConst ``RegTag.unknown, pos + 1)
  else if tag == 'P' then
    let (id, p1) := parseNatSemi arr (pos + 1)
    let (off, p2) := parseNatSemi arr p1
    (mkApp2 (mkConst ``RegTag.relPtr) (mkNatLit id) (mkBV64Expr off), p2)
  else
    -- 'Y' + ByteTag8
    let (bs, p1) := parseByteTag8Expr arr (pos + 1)
    (mkApp (mkConst ``RegTag.bytes) bs, p1)

private meta partial def parseGprTagTreeExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'E' then
    (mkApp (mkConst ``BinTree.empty) regTagTyExpr, pos + 1)
  else if tag == 'B' then
    let (l, p1) := parseGprTagTreeExpr arr (pos + 1)
    let (r, p2) := parseGprTagTreeExpr arr p1
    (mkApp3 (mkConst ``BinTree.branch) regTagTyExpr l r, p2)
  else
    -- 'T' + k; + RegTag
    let (k, p1) := parseNatSemi arr (pos + 1)
    let (rt, p2) := parseRegTagExpr arr p1
    (mkApp3 (mkConst ``BinTree.twig) regTagTyExpr (mkNatLit k) rt, p2)

private meta def parseVRegTagExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'C' then
    (mkConst ``VRegTag.conc, pos + 1)
  else if tag == 'U' then
    (mkConst ``VRegTag.unknown, pos + 1)
  else if tag == 'H' then
    (mkConst ``VRegTag.hiUnknown, pos + 1)
  else
    -- 'Y' + ByteTag8 lo + ByteTag8 hi
    let (lo, p1) := parseByteTag8Expr arr (pos + 1)
    let (hi, p2) := parseByteTag8Expr arr p1
    (mkApp2 (mkConst ``VRegTag.bytes) lo hi, p2)

private meta partial def parseVRegTagTreeExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'E' then
    (mkApp (mkConst ``BinTree.empty) vregTagTyExpr, pos + 1)
  else if tag == 'B' then
    let (l, p1) := parseVRegTagTreeExpr arr (pos + 1)
    let (r, p2) := parseVRegTagTreeExpr arr p1
    (mkApp3 (mkConst ``BinTree.branch) vregTagTyExpr l r, p2)
  else
    -- 'T' + k; + VRegTag
    let (k, p1) := parseNatSemi arr (pos + 1)
    let (vt, p2) := parseVRegTagExpr arr p1
    (mkApp3 (mkConst ``BinTree.twig) vregTagTyExpr (mkNatLit k) vt, p2)

private meta partial def parseByteTagTreeExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'E' then
    (mkApp (mkConst ``BinTree.empty) byteTagTyExpr, pos + 1)
  else if tag == 'B' then
    let (l, p1) := parseByteTagTreeExpr arr (pos + 1)
    let (r, p2) := parseByteTagTreeExpr arr p1
    (mkApp3 (mkConst ``BinTree.branch) byteTagTyExpr l r, p2)
  else
    -- 'T' + k; + ByteTag
    let (k, p1) := parseNatSemi arr (pos + 1)
    let (bt, p2) := parseByteTagExpr arr p1
    (mkApp3 (mkConst ``BinTree.twig) byteTagTyExpr (mkNatLit k) bt, p2)

private meta def parseLineTagExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'A' then
    (mkConst ``LineTag.allUnknown, pos + 1)
  else
    -- 'S' + BinTree ByteTag
    let (bt, p1) := parseByteTagTreeExpr arr (pos + 1)
    (mkApp (mkConst ``LineTag.sparse) bt, p1)

private meta partial def parseMemTagTreeExpr (arr : ByteArray) (pos : Nat) : Expr × Nat :=
  let tag := Char.ofNat (arr.get! pos).toNat
  if tag == 'E' then
    (mkApp (mkConst ``BinTree.empty) lineTagTyExpr, pos + 1)
  else if tag == 'B' then
    let (l, p1) := parseMemTagTreeExpr arr (pos + 1)
    let (r, p2) := parseMemTagTreeExpr arr p1
    (mkApp3 (mkConst ``BinTree.branch) lineTagTyExpr l r, p2)
  else
    -- 'T' + k; + LineTag
    let (k, p1) := parseNatSemi arr (pos + 1)
    let (lt, p2) := parseLineTagExpr arr p1
    (mkApp3 (mkConst ``BinTree.twig) lineTagTyExpr (mkNatLit k) lt, p2)

scoped elab "ckpt_gpr_tags " "[" ss:str,* "]" : term => do
  let joined := String.join (ss.getElems.toList.map TSyntax.getString)
  let (e, _) := parseGprTagTreeExpr joined.toByteArray 0
  return e

scoped elab "ckpt_vreg_tags " "[" ss:str,* "]" : term => do
  let joined := String.join (ss.getElems.toList.map TSyntax.getString)
  let (e, _) := parseVRegTagTreeExpr joined.toByteArray 0
  return e

scoped elab "ckpt_mem_tags " "[" ss:str,* "]" : term => do
  let joined := String.join (ss.getElems.toList.map TSyntax.getString)
  let (e, _) := parseMemTagTreeExpr joined.toByteArray 0
  return e

end ElabHelpers

end Symbolic.BugInjection.Disproofs.Impl.PartialCkptMacro
