/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWriteGeneral
public import VerifiedLibraries.RustStd.Proofs.Fmt.FormatInner
public import VerifiedLibraries.RustStd.Proofs.Fmt.StringFmtPool

import ProofLib.Arm64.Sep.Tactics

/-!
# Finite-Budget `SimpleFmtPiece` `core::fmt::write` & `format_inner` Pipeline (`VerifiedLibraries.RustStd.Proofs.Fmt.SimpleFmtPool`)

Placement-generic (`pl : LinkPlacement`), pool-polymorphic (`RawVecPoolOps B onExit pl`)
high-level formatting pipeline for simple Rust `format!` templates composed of short literals
(`1 ≤ len < 128`) and default placeholders (`0xc0`):
1. `SimpleFmtPiece` AST and pure capacity/budget/bytecode evaluators (`tplBytes`, `outBytes`,
   `argsRes`, `argsTable`, `runCap`, `runBudget`, `canRun`, `scanStep`, `estCap`, `argsOk`);
2. Finite-budget `core::fmt::write` contract (`fmtWriteSimplePoolSpec`, `fmt_write_simple_pool_{atom,sym}_ok`,
   `fmt_write_simple_pool_fnSpecAt`) lowered directly to ProofLib V5 `fmt_write_pieces_guarded_atom_ok`;
3. End-to-end `alloc::fmt::format::format_inner` driver (`formatInnerSimplePoolSpec`,
   `format_inner_simple_pool_{atom,sym}_ok`, `format_inner_simple_pool_fnSpecAt`) lowered directly
   to ProofLib V5 `format_inner_atom_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Mallocng

public section

/-! ## 1. `SimpleFmtPiece` AST & Pure Evaluators -/

/-- Simple template step: either a short literal (`1 ≤ len < 128`) or a default placeholder (`0xc0`). -/
inductive SimpleFmtPiece where
  | lit (bs : List (BitVec 8))
  | arg (valPtr fmtFn : BitVec 64) (argRes : SepProp) (argBytes : List (BitVec 8))

/-- Leading template bytecode byte of a `SimpleFmtPiece`. -/
@[expose] def SimpleFmtPiece.firstByte : SimpleFmtPiece → BitVec 8
  | .lit bs => BitVec.ofNat 8 bs.length
  | .arg _ _ _ _ => 0xc0#8

/-- Null-terminated `core::fmt::Arguments` bytecode encoding of a `SimpleFmtPiece` sequence. -/
@[expose] def SimpleFmtPiece.tplBytes : List SimpleFmtPiece → List (BitVec 8)
  | [] => [0x00#8]
  | .lit bs :: rest => BitVec.ofNat 8 bs.length :: (bs ++ SimpleFmtPiece.tplBytes rest)
  | .arg _ _ _ _ :: rest => 0xc0#8 :: SimpleFmtPiece.tplBytes rest

/-- Concatenated formatted output bytes produced by a `SimpleFmtPiece` sequence. -/
@[expose] def SimpleFmtPiece.outBytes : List SimpleFmtPiece → List (BitVec 8)
  | [] => []
  | .lit bs :: rest => bs ++ SimpleFmtPiece.outBytes rest
  | .arg _ _ _ argBytes :: rest => argBytes ++ SimpleFmtPiece.outBytes rest

/-- Separating conjunction of all argument resources in a `SimpleFmtPiece` sequence. -/
@[expose] def SimpleFmtPiece.argsRes : List SimpleFmtPiece → SepProp
  | [] => emp
  | .lit _ :: rest => SimpleFmtPiece.argsRes rest
  | .arg _ _ r _ :: rest => r ∗ SimpleFmtPiece.argsRes rest

/-- 16-byte-entry `(valPtr, fmtFn)` argument table at `argsPtr` starting at slot `idx`. -/
@[expose] def SimpleFmtPiece.argsTable (argsPtr : BitVec 64) (idx : Nat) :
    List SimpleFmtPiece → SepProp
  | [] => emp
  | .lit _ :: rest => SimpleFmtPiece.argsTable argsPtr idx rest
  | .arg valPtr fmtFn _ _ :: rest =>
      ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * idx)) .full valPtr ∗
      ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * idx + 8)) .full fmtFn ∗
      SimpleFmtPiece.argsTable argsPtr (idx + 1) rest

/-- Resulting `String` capacity after running `pieces` from `(curCap, curLen)`. -/
@[expose] def SimpleFmtPiece.runCap (curCap curLen : Nat) : List SimpleFmtPiece → Nat
  | [] => curCap
  | .lit bs :: rest =>
      SimpleFmtPiece.runCap (optGrowU8Cap curCap curLen bs.length) (curLen + bs.length) rest
  | .arg _ _ _ argBytes :: rest =>
      SimpleFmtPiece.runCap (optGrowU8Cap curCap curLen argBytes.length) (curLen + argBytes.length) rest

/-- Resulting allocator pool state after running `pieces` from `(b, curCap, curLen)`. -/
@[expose] def SimpleFmtPiece.runBudget {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (b : B) (curCap curLen : Nat) : List SimpleFmtPiece → B
  | [] => b
  | .lit bs :: rest =>
      SimpleFmtPiece.runBudget ops (ops.afterWriteU8 b curCap curLen bs.length)
        (optGrowU8Cap curCap curLen bs.length) (curLen + bs.length) rest
  | .arg _ _ _ argBytes :: rest =>
      SimpleFmtPiece.runBudget ops (ops.afterWriteU8 b curCap curLen argBytes.length)
        (optGrowU8Cap curCap curLen argBytes.length) (curLen + argBytes.length) rest

/-- Per-piece literal-length and finite-budget growth obligations across `pieces`. -/
@[expose] def SimpleFmtPiece.canRun {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (b : B) (curCap curLen maxReq : Nat) : List SimpleFmtPiece → Prop
  | [] => True
  | .lit bs :: rest =>
      1 ≤ bs.length ∧ bs.length < 128 ∧
      ops.CanWriteU8 b curCap curLen bs.length maxReq ∧
      SimpleFmtPiece.canRun ops (ops.afterWriteU8 b curCap curLen bs.length)
        (optGrowU8Cap curCap curLen bs.length) (curLen + bs.length) maxReq rest
  | .arg _ _ _ argBytes :: rest =>
      ops.CanWriteU8 b curCap curLen argBytes.length maxReq ∧
      SimpleFmtPiece.canRun ops (ops.afterWriteU8 b curCap curLen argBytes.length)
        (optGrowU8Cap curCap curLen argBytes.length) (curLen + argBytes.length) maxReq rest

/-- Literal-length and starts-with-placeholder scan matching `format_inner`'s capacity estimator. -/
@[expose] def SimpleFmtPiece.scanStep (litAcc : Nat) (swAcc : Bool) :
    List SimpleFmtPiece → Nat × Bool
  | [] => (litAcc, swAcc)
  | .lit bs :: rest => scanStep (litAcc + bs.length) swAcc rest
  | .arg _ _ _ _ :: rest => scanStep litAcc (swAcc || decide (litAcc = 0)) rest

/-- Initial `String` capacity preallocated by `alloc::fmt::format::format_inner` for `ps`. -/
@[expose] def SimpleFmtPiece.estCap (ps : List SimpleFmtPiece) : Nat :=
  let res := scanStep 0 false ps
  if res.2 && res.1 < 16 then 0 else 2 * res.1

/-- Pool-polymorphic argument callback obligations across `pieces`. -/
@[expose] def SimpleFmtPiece.argsOk {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (ctx : SepProp) [SepPersistent ctx]
    (argStk : Nat) (outStrPtr : BitVec 64) (maxReq : Nat)
    (b : B) (curCap : Nat) (curBs : List (BitVec 8)) : List SimpleFmtPiece → Prop
  | [] => True
  | .lit bs :: rest =>
      SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq
        (ops.afterWriteU8 b curCap curBs.length bs.length)
        (optGrowU8Cap curCap curBs.length bs.length) (curBs ++ bs) rest
  | .arg valPtr fmtFn argRes argBytes :: rest =>
      (∀ (fmtPtr oldPtr : BitVec 64),
        fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
        AbiCallOk onExit fmtFn ctx
          { stackNeed := argStk
            pre := fun rb =>
              ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
              argRes ∗
              ptsTo fmtPtr .full
                (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id)
                  defaultFmtFlags 0#16 0#16) ∗
              RustVecU8AtPtr ops.Block outStrPtr curCap oldPtr curBs maxReq ∗
              ops.Heap b
            post := fun _ rb' =>
              ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
              argRes ∗
              ptsTo fmtPtr .full
                (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id)
                  defaultFmtFlags 0#16 0#16) ∗
              ∃ₛ newPtr : BitVec 64,
                RustVecU8AtPtr ops.Block outStrPtr
                  (optGrowU8Cap curCap curBs.length argBytes.length) newPtr (curBs ++ argBytes) maxReq ∗
                ops.Heap (ops.afterWriteU8 b curCap curBs.length argBytes.length) }) ∧
      SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq
        (ops.afterWriteU8 b curCap curBs.length argBytes.length)
        (optGrowU8Cap curCap curBs.length argBytes.length) (curBs ++ argBytes) rest

end

/-! ## 2. Private Bridge Lemmas to `FmtWriteGeneral` & `FormatInner` -/

private def SimpleFmtPiece.toFmtPieces : List SimpleFmtPiece → List FmtPiece
  | [] => []
  | .lit bs :: rest => .litShort bs :: toFmtPieces rest
  | .arg _ _ _ _ :: rest => .argDefault :: toFmtPieces rest

private def SimpleFmtPiece.toFmtArgs {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) :
    List SimpleFmtPiece → List (FmtArgEntry (StringPoolFmtState B))
  | [] => []
  | .lit _ :: rest => toFmtArgs ops rest
  | .arg valPtr fmtFn argRes argBytes :: rest =>
      { valPtr := valPtr
        fmtFn := fmtFn
        res := argRes
        rel := fun s s' failed => failed = false ∧ s' = stringPoolStep ops s argBytes } ::
      toFmtArgs ops rest

private def SimpleFmtPiece.runState {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (s : StringPoolFmtState B) : List SimpleFmtPiece → StringPoolFmtState B
  | [] => s
  | .lit bs :: rest => runState ops (stringPoolStep ops s bs) rest
  | .arg _ _ _ argBytes :: rest => runState ops (stringPoolStep ops s argBytes) rest

private theorem runState_eq {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece) (s : StringPoolFmtState B),
      SimpleFmtPiece.runState ops s ps =
        ⟨SimpleFmtPiece.runCap s.cap s.bs.length ps,
         s.bs ++ SimpleFmtPiece.outBytes ps,
         SimpleFmtPiece.runBudget ops s.b s.cap s.bs.length ps⟩
  | [], s => by simp [SimpleFmtPiece.runState, SimpleFmtPiece.runCap, SimpleFmtPiece.outBytes,
      SimpleFmtPiece.runBudget]
  | .lit bs :: rest, s => by
      simp only [SimpleFmtPiece.runState, SimpleFmtPiece.runCap, SimpleFmtPiece.outBytes,
        SimpleFmtPiece.runBudget]
      rw [runState_eq ops rest (stringPoolStep ops s bs)]
      simp [stringPoolStep, List.append_assoc]
  | .arg _ _ _ argBytes :: rest, s => by
      simp only [SimpleFmtPiece.runState, SimpleFmtPiece.runCap, SimpleFmtPiece.outBytes,
        SimpleFmtPiece.runBudget]
      rw [runState_eq ops rest (stringPoolStep ops s argBytes)]
      simp [stringPoolStep, List.append_assoc]

private theorem runState_append {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) :
    ∀ (p1 p2 : List SimpleFmtPiece) (s : StringPoolFmtState B),
      SimpleFmtPiece.runState ops s (p1 ++ p2) =
        SimpleFmtPiece.runState ops (SimpleFmtPiece.runState ops s p1) p2
  | [], _, _ => rfl
  | .lit _ :: rest, p2, _ => runState_append ops rest p2 _
  | .arg _ _ _ _ :: rest, p2, _ => runState_append ops rest p2 _

private theorem toFmtPieces_append :
    ∀ (p1 p2 : List SimpleFmtPiece),
      SimpleFmtPiece.toFmtPieces (p1 ++ p2) =
        SimpleFmtPiece.toFmtPieces p1 ++ SimpleFmtPiece.toFmtPieces p2
  | [], _ => rfl
  | .lit _ :: rest, p2 => congrArg (List.cons _) (toFmtPieces_append rest p2)
  | .arg _ _ _ _ :: rest, p2 => congrArg (List.cons _) (toFmtPieces_append rest p2)

private theorem toFmtArgs_append {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) :
    ∀ (p1 p2 : List SimpleFmtPiece),
      SimpleFmtPiece.toFmtArgs ops (p1 ++ p2) =
        SimpleFmtPiece.toFmtArgs ops p1 ++ SimpleFmtPiece.toFmtArgs ops p2
  | [], _ => rfl
  | .lit _ :: rest, p2 => toFmtArgs_append ops rest p2
  | .arg _ _ _ _ :: rest, p2 => congrArg (List.cons _) (toFmtArgs_append ops rest p2)

private theorem toFmtArgs_length_le {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece), (SimpleFmtPiece.toFmtArgs ops ps).length ≤ ps.length
  | [] => Nat.le_refl 0
  | .lit _ :: rest => Nat.le_trans (toFmtArgs_length_le ops rest) (Nat.le_succ _)
  | .arg _ _ _ _ :: rest => Nat.succ_le_succ (toFmtArgs_length_le ops rest)

private theorem fmtPiecesNextArgIdx_toFmtPieces {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece) (idx : Nat),
      fmtPiecesNextArgIdx (SimpleFmtPiece.toFmtPieces ps) idx =
        idx + (SimpleFmtPiece.toFmtArgs ops ps).length
  | [], idx => by simp [SimpleFmtPiece.toFmtPieces, SimpleFmtPiece.toFmtArgs, fmtPiecesNextArgIdx]
  | .lit _ :: rest, idx => by
      simp only [SimpleFmtPiece.toFmtPieces, SimpleFmtPiece.toFmtArgs, fmtPiecesNextArgIdx,
        FmtPiece.nextArgIdx]
      exact fmtPiecesNextArgIdx_toFmtPieces ops rest idx
  | .arg _ _ _ _ :: rest, idx => by
      simp only [SimpleFmtPiece.toFmtPieces, SimpleFmtPiece.toFmtArgs, fmtPiecesNextArgIdx,
        FmtPiece.nextArgIdx, List.length_cons]
      rw [fmtPiecesNextArgIdx_toFmtPieces ops rest (idx + 1)]
      omega

private theorem toFmtPieces_split :
    ∀ (ps : List SimpleFmtPiece) (pref suf : List FmtPiece) (p : FmtPiece),
      SimpleFmtPiece.toFmtPieces ps = pref ++ p :: suf →
      ∃ (ps1 ps2 : List SimpleFmtPiece) (sp : SimpleFmtPiece),
        ps = ps1 ++ sp :: ps2 ∧
        SimpleFmtPiece.toFmtPieces ps1 = pref ∧
        SimpleFmtPiece.toFmtPieces [sp] = [p] ∧
        SimpleFmtPiece.toFmtPieces ps2 = suf
  | [], pref, _, _, h => by cases pref <;> simp [SimpleFmtPiece.toFmtPieces] at h
  | sp :: rest, [], suf, p, h => by
      cases sp with
      | lit bs =>
        simp only [SimpleFmtPiece.toFmtPieces, List.nil_append, List.cons.injEq] at h
        exact ⟨[], rest, .lit bs, rfl, rfl, by simp [SimpleFmtPiece.toFmtPieces, h.1], h.2⟩
      | arg vp ff r ab =>
        simp only [SimpleFmtPiece.toFmtPieces, List.nil_append, List.cons.injEq] at h
        exact ⟨[], rest, .arg vp ff r ab, rfl, rfl, by simp [SimpleFmtPiece.toFmtPieces, h.1], h.2⟩
  | sp :: rest, p0 :: pref, suf, p, h => by
      cases sp with
      | lit bs =>
        simp only [SimpleFmtPiece.toFmtPieces, List.cons_append, List.cons.injEq] at h
        obtain ⟨ps1, ps2, sp', hEq, hP1, hSp, hP2⟩ := toFmtPieces_split rest pref suf p h.2
        exact ⟨.lit bs :: ps1, ps2, sp', by simp [hEq],
          by simp [SimpleFmtPiece.toFmtPieces, h.1, hP1], hSp, hP2⟩
      | arg vp ff r ab =>
        simp only [SimpleFmtPiece.toFmtPieces, List.cons_append, List.cons.injEq] at h
        obtain ⟨ps1, ps2, sp', hEq, hP1, hSp, hP2⟩ := toFmtPieces_split rest pref suf p h.2
        exact ⟨.arg vp ff r ab :: ps1, ps2, sp', by simp [hEq],
          by simp [SimpleFmtPiece.toFmtPieces, h.1, hP1], hSp, hP2⟩

private theorem fmtTemplateBytes_toFmtPieces :
    ∀ (ps : List SimpleFmtPiece),
      fmtTemplateBytes (SimpleFmtPiece.toFmtPieces ps) = SimpleFmtPiece.tplBytes ps
  | [] => rfl
  | .lit bs :: rest => by
      simp only [SimpleFmtPiece.toFmtPieces, fmtTemplateBytes, List.flatMap_cons,
        FmtPiece.bytes, SimpleFmtPiece.tplBytes, List.cons_append, List.append_assoc]
      congr 1; congr 1
      exact fmtTemplateBytes_toFmtPieces rest
  | .arg _ _ _ _ :: rest => by
      simp only [SimpleFmtPiece.toFmtPieces, fmtTemplateBytes, List.flatMap_cons,
        FmtPiece.bytes, SimpleFmtPiece.tplBytes, List.cons_append]
      congr 1
      exact fmtTemplateBytes_toFmtPieces rest

private theorem fmtArgsRes_toFmtArgs {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece),
      fmtArgsRes (SimpleFmtPiece.toFmtArgs ops ps) = SimpleFmtPiece.argsRes ps
  | [] => rfl
  | .lit _ :: rest => fmtArgsRes_toFmtArgs ops rest
  | .arg _ _ _ _ :: rest => by
      simp only [SimpleFmtPiece.toFmtArgs, fmtArgsRes, SimpleFmtPiece.argsRes]
      rw [fmtArgsRes_toFmtArgs ops rest]

private theorem fmtArgsTableBytes_length {σ : Type} :
    ∀ (args : List (FmtArgEntry σ)), (fmtArgsTableBytes args).length = 16 * args.length
  | [] => rfl
  | _ :: rest => by
      simp only [fmtArgsTableBytes, List.flatMap_cons, List.length_append,
        AtomSep.length_leBytes64, List.length_cons]
      have ih := fmtArgsTableBytes_length rest
      dsimp only [fmtArgsTableBytes] at ih
      omega

private theorem argsTable_eq_ptsTo_fmtArgsTableBytes {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece) (argsPtr : BitVec 64) (idx : Nat),
      16 * (SimpleFmtPiece.toFmtArgs ops ps).length ≤ 2 ^ 64 →
      SimpleFmtPiece.argsTable argsPtr idx ps =
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) .full
          (fmtArgsTableBytes (SimpleFmtPiece.toFmtArgs ops ps))
  | [], argsPtr, idx, _ => by
      simp [SimpleFmtPiece.argsTable, SimpleFmtPiece.toFmtArgs, fmtArgsTableBytes, ptsTo_nil]
  | .lit _ :: rest, argsPtr, idx, hlen =>
      argsTable_eq_ptsTo_fmtArgsTableBytes ops rest argsPtr idx hlen
  | .arg valPtr fmtFn argRes argBytes :: rest, argsPtr, idx, hlen => by
      dsimp only [SimpleFmtPiece.argsTable, SimpleFmtPiece.toFmtArgs]
      have hflat : fmtArgsTableBytes
            ({ valPtr := valPtr, fmtFn := fmtFn, res := argRes,
               rel := fun s s' f => f = false ∧ s' = stringPoolStep ops s argBytes } ::
              SimpleFmtPiece.toFmtArgs ops rest) =
          (leBytes64 valPtr ++ leBytes64 fmtFn) ++
            fmtArgsTableBytes (SimpleFmtPiece.toFmtArgs ops rest) := rfl
      rw [hflat]
      have hlenRest : 16 * (SimpleFmtPiece.toFmtArgs ops rest).length ≤ 2 ^ 64 := by
        simp only [SimpleFmtPiece.toFmtArgs, List.length_cons] at hlen; omega
      have hrest := argsTable_eq_ptsTo_fmtArgsTableBytes ops rest argsPtr (idx + 1) hlenRest
      rw [hrest]
      have hlenBytes : (fmtArgsTableBytes (SimpleFmtPiece.toFmtArgs ops rest)).length =
          16 * (SimpleFmtPiece.toFmtArgs ops rest).length :=
        fmtArgsTableBytes_length _
      have h16 : (leBytes64 valPtr ++ leBytes64 fmtFn).length +
          (fmtArgsTableBytes (SimpleFmtPiece.toFmtArgs ops rest)).length ≤ 2 ^ 64 := by
        simp only [List.length_append, AtomSep.length_leBytes64, hlenBytes]
        simp only [SimpleFmtPiece.toFmtArgs, List.length_cons] at hlen; omega
      have h8 : (leBytes64 valPtr).length + (leBytes64 fmtFn).length ≤ 2 ^ 64 := by simp
      dsimp only [ptsToU64]
      rw [ptsTo_append (bs1 := leBytes64 valPtr ++ leBytes64 fmtFn) h16,
          ptsTo_append (bs1 := leBytes64 valPtr) h8]
      simp only [List.length_append, AtomSep.length_leBytes64, BitVec.add_assoc]
      have h8addr : BitVec.ofNat 64 (16 * idx) + 8#64 = BitVec.ofNat 64 (16 * idx + 8) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      have h16addr : BitVec.ofNat 64 (16 * idx) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
            show 16 * idx + 16 = 16 * (idx + 1) by omega]
      rw [h8addr, h16addr, sepConj_assoc]

private theorem fmtPiecesArgsValid_toFmtPieces {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (allArgs : List (FmtArgEntry (StringPoolFmtState B))) :
    ∀ (ps : List SimpleFmtPiece) (b : B) (curCap curLen maxReq idx : Nat),
      idx + (SimpleFmtPiece.toFmtArgs ops ps).length ≤ allArgs.length →
      SimpleFmtPiece.canRun ops b curCap curLen maxReq ps →
      FmtPiecesArgsValid allArgs (SimpleFmtPiece.toFmtPieces ps) idx
  | [], _, _, _, _, _, _, _ => trivial
  | .lit bs :: rest, b, curCap, curLen, maxReq, idx, hidx, ⟨h1, h128, _, hrest⟩ => by
      simp only [SimpleFmtPiece.toFmtPieces, FmtPiecesArgsValid]
      exact ⟨⟨h1, h128⟩, fmtPiecesArgsValid_toFmtPieces ops allArgs rest _ _ _ _ idx hidx hrest⟩
  | .arg _ _ _ _ :: rest, b, curCap, curLen, maxReq, idx, hidx, ⟨_, hrest⟩ => by
      simp only [SimpleFmtPiece.toFmtPieces, FmtPiecesArgsValid]
      simp only [SimpleFmtPiece.toFmtArgs, List.length_cons] at hidx
      exact ⟨by omega, fmtPiecesArgsValid_toFmtPieces ops allArgs rest _ _ _ _ (idx + 1) (by omega) hrest⟩

private theorem stepRel_simple_det {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl)
    (allArgs : List (FmtArgEntry (StringPoolFmtState B))) :
    ∀ (ps : List SimpleFmtPiece) (argIdx : Nat) (s sOut : StringPoolFmtState B) (failed : Bool),
      allArgs.drop argIdx = SimpleFmtPiece.toFmtArgs ops ps ++ allArgs.drop (argIdx + (SimpleFmtPiece.toFmtArgs ops ps).length) →
      FmtWriteStepRel (stringPoolOnWrite ops) allArgs (SimpleFmtPiece.toFmtPieces ps) argIdx s sOut failed →
      failed = false ∧ sOut = SimpleFmtPiece.runState ops s ps
  | [], _, s, sOut, failed, _, hrel => by
      rcases hrel with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | .lit bs :: rest, argIdx, s, sOut, failed, hdrop, hrel => by
      simp only [SimpleFmtPiece.toFmtPieces, FmtWriteStepRel, stringPoolOnWrite] at hrel
      rcases hrel with ⟨_, hbad, _⟩ | ⟨sMid, ⟨_, hsMid⟩, hrest⟩
      · cases hbad
      · subst hsMid
        exact stepRel_simple_det ops allArgs rest argIdx (stringPoolStep ops s bs) sOut failed hdrop hrest
  | .arg valPtr fmtFn argRes argBytes :: rest, argIdx, s, sOut, failed, hdrop, hrel => by
      simp only [SimpleFmtPiece.toFmtPieces, FmtWriteStepRel] at hrel
      have hat : allArgs[argIdx]? = some
          { valPtr := valPtr, fmtFn := fmtFn, res := argRes,
            rel := fun s s' f => f = false ∧ s' = stringPoolStep ops s argBytes } := by
        have hget := congrArg (·[0]?) hdrop
        simp only [List.getElem?_drop, Nat.add_zero, SimpleFmtPiece.toFmtArgs, List.cons_append,
          List.getElem?_cons_zero] at hget
        exact hget
      have hargRel : ∀ s1 s2 f, fmtArgRelAt allArgs argIdx s1 s2 f ↔
          (f = false ∧ s2 = stringPoolStep ops s1 argBytes) := by
        have hlem : ∀ (l : List (FmtArgEntry (StringPoolFmtState B))) (i : Nat) (e : FmtArgEntry (StringPoolFmtState B)),
            l[i]? = some e → fmtArgRelAt l i = e.rel := by
          intro l; induction l with
          | nil => intro i e h; simp at h
          | cons a tl ih =>
            intro i e h
            cases i with
            | zero => simp at h; subst h; rfl
            | succ i => exact ih i e (by simpa using h)
        intro s1 s2 f
        rw [hlem allArgs argIdx _ hat]
      rcases hrel with ⟨rfl, hbad⟩ | ⟨sMid, hstep, hrest⟩
      · have := (hargRel s sOut true).mp hbad; cases this.1
      · obtain ⟨_, hsMid⟩ := (hargRel s sMid false).mp hstep
        subst hsMid
        have hdrop' : allArgs.drop (argIdx + 1) =
            SimpleFmtPiece.toFmtArgs ops rest ++ allArgs.drop (argIdx + 1 + (SimpleFmtPiece.toFmtArgs ops rest).length) := by
          have htl := congrArg List.tail hdrop
          simp only [List.tail_drop, SimpleFmtPiece.toFmtArgs, List.cons_append, List.tail_cons,
            List.length_cons] at htl
          simpa [Nat.add_assoc, Nat.add_comm 1] using htl
        exact stepRel_simple_det ops allArgs rest (argIdx + 1)
          (stringPoolStep ops s argBytes) sOut failed hdrop' hrest

private theorem canRun_split {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps1 ps2 : List SimpleFmtPiece) (s : StringPoolFmtState B) (maxReq : Nat),
      SimpleFmtPiece.canRun ops s.b s.cap s.bs.length maxReq (ps1 ++ ps2) →
      let s1 := SimpleFmtPiece.runState ops s ps1
      SimpleFmtPiece.canRun ops s1.b s1.cap s1.bs.length maxReq ps2
  | [], _, _, _, h => h
  | .lit bs :: rest, ps2, s, maxReq, ⟨_, _, _, hrest⟩ => by
      have h := canRun_split ops rest ps2 (stringPoolStep ops s bs) maxReq (by simpa [stringPoolStep] using hrest)
      simpa [SimpleFmtPiece.runState] using h
  | .arg _ _ _ argBytes :: rest, ps2, s, maxReq, ⟨_, hrest⟩ => by
      have h := canRun_split ops rest ps2 (stringPoolStep ops s argBytes) maxReq (by simpa [stringPoolStep] using hrest)
      simpa [SimpleFmtPiece.runState] using h

private theorem argsOk_split {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (ctx : SepProp) [SepPersistent ctx]
    (argStk : Nat) (outStrPtr : BitVec 64) (maxReq : Nat) :
    ∀ (ps1 ps2 : List SimpleFmtPiece) (s : StringPoolFmtState B),
      SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq s.b s.cap s.bs (ps1 ++ ps2) →
      let s1 := SimpleFmtPiece.runState ops s ps1
      SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq s1.b s1.cap s1.bs ps2
  | [], _, _, h => h
  | .lit bs :: rest, ps2, s, hrest => by
      have h := argsOk_split ops ctx argStk outStrPtr maxReq rest ps2 (stringPoolStep ops s bs)
        (by simpa [SimpleFmtPiece.argsOk, stringPoolStep] using hrest)
      simpa [SimpleFmtPiece.runState] using h
  | .arg _ _ _ argBytes :: rest, ps2, s, ⟨_, hrest⟩ => by
      have h := argsOk_split ops ctx argStk outStrPtr maxReq rest ps2 (stringPoolStep ops s argBytes)
        (by simpa [stringPoolStep] using hrest)
      simpa [SimpleFmtPiece.runState] using h

private theorem outBytes_append :
    ∀ (p1 p2 : List SimpleFmtPiece),
      SimpleFmtPiece.outBytes (p1 ++ p2) = SimpleFmtPiece.outBytes p1 ++ SimpleFmtPiece.outBytes p2
  | [], _ => rfl
  | .lit bs :: rest, p2 => by simp [SimpleFmtPiece.outBytes, outBytes_append rest p2, List.append_assoc]
  | .arg _ _ _ ab :: rest, p2 => by simp [SimpleFmtPiece.outBytes, outBytes_append rest p2, List.append_assoc]

private theorem canRun_lits_valid {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) :
    ∀ (ps : List SimpleFmtPiece) (b : B) (curCap curLen maxReq : Nat),
      SimpleFmtPiece.canRun ops b curCap curLen maxReq ps →
      ∀ bs, .lit bs ∈ ps → 1 ≤ bs.length ∧ bs.length < 128
  | [], _, _, _, _, _, _, h => by cases h
  | .lit bs0 :: rest, b, curCap, curLen, maxReq, ⟨h1, h128, _, hrest⟩, bs, hmem => by
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hTail
      · injection hEq with hEq; subst hEq; exact ⟨h1, h128⟩
      · exact canRun_lits_valid ops rest _ _ _ _ hrest bs hTail
  | .arg _ _ _ _ :: rest, b, curCap, curLen, maxReq, ⟨_, hrest⟩, bs, hmem => by
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hTail
      · cases hEq
      · exact canRun_lits_valid ops rest _ _ _ _ hrest bs hTail

private theorem formatTemplateScanFuel_simple :
    ∀ (ps : List SimpleFmtPiece) (pref : List (BitVec 8)) (fuel litAcc : Nat) (swAcc : Bool),
      ps.length < fuel →
      (∀ bs, .lit bs ∈ ps → 1 ≤ bs.length ∧ bs.length < 128) →
      formatTemplateScanFuel fuel (pref ++ SimpleFmtPiece.tplBytes ps) pref.length litAcc swAcc =
        let res := SimpleFmtPiece.scanStep litAcc swAcc ps
        some (if res.2 && res.1 < 16 then 0 else 2 * res.1)
  | [], pref, fuel, litAcc, swAcc, hfuel, _ => by
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [SimpleFmtPiece.tplBytes, SimpleFmtPiece.scanStep, formatTemplateScanFuel]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte]
        rw [Bool.and_comm, Nat.mul_comm]
        rfl
  | .lit bs :: rest, pref, fuel, litAcc, swAcc, hfuel, hlits => by
      cases fuel with
      | zero => omega
      | succ f =>
        have ⟨h1, h128⟩ := hlits bs (List.mem_cons_self ..)
        have hne0 : (BitVec.ofNat 8 bs.length == 0#8) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 256)] at ht
          omega
        have htoNat : (BitVec.ofNat 8 bs.length).toNat = bs.length := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 256)]
        simp only [SimpleFmtPiece.tplBytes, SimpleFmtPiece.scanStep, formatTemplateScanFuel]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        simp only [List.getElem?_cons_zero, hne0, Bool.false_eq_true, ↓reduceIte, htoNat, h128]
        have hre : pref ++ BitVec.ofNat 8 bs.length :: (bs ++ SimpleFmtPiece.tplBytes rest) =
            (pref ++ BitVec.ofNat 8 bs.length :: bs) ++ SimpleFmtPiece.tplBytes rest := by
          simp [List.append_assoc]
        have hlen : (pref ++ BitVec.ofNat 8 bs.length :: bs).length = pref.length + 1 + bs.length := by
          simp [List.length_append]; omega
        rw [hre, ← hlen]
        exact formatTemplateScanFuel_simple rest (pref ++ BitVec.ofNat 8 bs.length :: bs) f
          (litAcc + bs.length) swAcc (by simp at hfuel; omega)
          (fun b hb => hlits b (List.mem_cons_of_mem _ hb))
  | .arg _ _ _ _ :: rest, pref, fuel, litAcc, swAcc, hfuel, hlits => by
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [SimpleFmtPiece.tplBytes, SimpleFmtPiece.scanStep, formatTemplateScanFuel]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        simp only [List.getElem?_cons_zero, show (0xc0#8 == 0#8) = false by decide,
          show ¬ ((0xc0#8 : BitVec 8).toNat < 0x80) by decide,
          show (0xc0#8 == 0x80#8) = false by decide,
          show formatPlaceholderSkip 0xc0#8 = 0 by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hre : pref ++ 0xc0#8 :: SimpleFmtPiece.tplBytes rest =
            (pref ++ [0xc0#8]) ++ SimpleFmtPiece.tplBytes rest := by
          simp [List.append_assoc]
        have hlen : (pref ++ [0xc0#8]).length = pref.length + 1 := by simp
        rw [hre, ← hlen]
        exact formatTemplateScanFuel_simple rest (pref ++ [0xc0#8]) f litAcc
          (swAcc || decide (litAcc = 0)) (by simp at hfuel; omega)
          (fun b hb => hlits b (List.mem_cons_of_mem _ hb))

private theorem tplBytes_length_gt :
    ∀ (ps : List SimpleFmtPiece), ps.length < (SimpleFmtPiece.tplBytes ps).length
  | [] => by decide
  | .lit bs :: rest => by
      simp only [SimpleFmtPiece.tplBytes, List.length_cons, List.length_append]
      have := tplBytes_length_gt rest; omega
  | .arg _ _ _ _ :: rest => by
      simp only [SimpleFmtPiece.tplBytes, List.length_cons]
      have := tplBytes_length_gt rest; omega

public section

/-- Pure capacity-estimator equivalence connecting `FormatInner.formatInnerEstCap` to
    `SimpleFmtPiece.estCap` on any valid `SimpleFmtPiece` list. -/
theorem formatInnerEstCap_simple (pieces : List SimpleFmtPiece) (argsPtr : BitVec 64)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hlits : ∀ bs, .lit bs ∈ pieces → 1 ≤ bs.length ∧ bs.length < 128) :
    formatInnerEstCap (SimpleFmtPiece.tplBytes pieces) argsPtr =
      some (SimpleFmtPiece.estCap pieces) := by
  dsimp only [formatInnerEstCap, SimpleFmtPiece.estCap]
  simp only [hargs_even, Bool.false_eq_true, ↓reduceIte]
  have h := formatTemplateScanFuel_simple pieces [] ((SimpleFmtPiece.tplBytes pieces).length + 1)
    0 false (Nat.lt_succ_of_lt (tplBytes_length_gt pieces)) hlits
  simpa using h

/-! ## 3. Finite-Budget `SimpleFmtPiece` `core::fmt::write` -/

/-- Finite-budget `core::fmt::write` specification over any `SimpleFmtPiece` sequence targeting a
    `String` backed by `ops : RawVecPoolOps`. -/
@[expose] def fmtWriteSimplePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (argStk : Nat)
    (outStrPtr initPtr templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac)
    (estCap : Nat) (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max argStk (stringPoolWriteStackNeed ops)
  pre := fun rb =>
    ⌜rb.x0 = outStrPtr ∧
      rb.x1 = pl.atomAddr allocStringFmtVtableAtom.id ∧
      rb.x2 = templatePtr ∧
      rb.x3 = argsPtr⌝ ∗
    RustVecU8AtPtr ops.Block outStrPtr estCap initPtr [] maxReq ∗
    ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
    ops.Heap b ∗
    SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
    SimpleFmtPiece.argsRes pieces
  post := fun _ rb' =>
    let outCap := SimpleFmtPiece.runCap estCap 0 pieces
    let bOut := SimpleFmtPiece.runBudget ops b estCap 0 pieces
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ∃ₛ outPtr : BitVec 64,
      RustVecU8AtPtr ops.Block outStrPtr outCap outPtr (SimpleFmtPiece.outBytes pieces) maxReq ∗
      ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
      ops.Heap bOut ∗
      SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
      SimpleFmtPiece.argsRes pieces

#derive_abi_frames fmtWriteSimplePoolSpec

/-- Placement-generic finite-budget `core::fmt::write` proof for any `SimpleFmtPiece` sequence
    targeting a `String` backed by `ops : RawVecPoolOps`. -/
theorem fmt_write_simple_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (outStrPtr initPtr templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac)
    (estCap : Nat) (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan : SimpleFmtPiece.canRun ops b estCap 0 maxReq pieces)
    (hargs : SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq b estCap [] pieces)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx
      (fmtWriteSimplePoolSpec ops argStk outStrPtr initPtr templatePtr argsPtr dqTpl
        estCap b pieces maxReq) := by
  let vt := stringPoolFmtVtable ops hws maxReq
  let s0 : StringPoolFmtState B := ⟨estCap, [], b⟩
  let fPieces := SimpleFmtPiece.toFmtPieces pieces
  let fArgs := SimpleFmtPiece.toFmtArgs ops pieces
  have hfArgs_lt : fArgs.length < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (toFmtArgs_length_le ops pieces) hpieces_lt
  have hEvenAnd : argsPtr &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; rw [hargs_even]; simp
    · have : (1#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        exact Bool.eq_false_iff.mpr (by intro h; rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; exact h0 h)
      simp [this]
  have hValid : FmtPiecesArgsValid fArgs fPieces 0 :=
    fmtPiecesArgsValid_toFmtPieces ops fArgs pieces b estCap 0 maxReq 0 (by simp [fArgs]) hcan
  have hCanWrite : FmtPiecesCanWrite vt.onWrite vt.canWrite fPieces fArgs s0 := by
    intro pref suf p bs hSp hLit sCur hPrefRel
    obtain ⟨ps1, ps2, sp, hPsEq, hP1, hSpEq, _⟩ := toFmtPieces_split pieces pref suf p hSp
    have hdrop : fArgs.drop 0 =
        SimpleFmtPiece.toFmtArgs ops ps1 ++ fArgs.drop (0 + (SimpleFmtPiece.toFmtArgs ops ps1).length) := by
      have heq : fArgs = SimpleFmtPiece.toFmtArgs ops ps1 ++ SimpleFmtPiece.toFmtArgs ops (sp :: ps2) := by
        dsimp only [fArgs]; rw [hPsEq, toFmtArgs_append]
      rw [heq]; simp [List.drop_append]
    have ⟨_, hsCur⟩ := stepRel_simple_det ops fArgs ps1 0 s0 sCur false hdrop (by rwa [hP1])
    subst hsCur
    cases sp with
    | arg _ _ _ _ =>
      simp only [SimpleFmtPiece.toFmtPieces, List.cons.injEq, and_true] at hSpEq
      rcases hLit with rfl | rfl <;> cases hSpEq
    | lit bs' =>
      simp only [SimpleFmtPiece.toFmtPieces, List.cons.injEq, and_true] at hSpEq
      rcases hLit with rfl | rfl
      · injection hSpEq with hBsEq; subst bs'
        have hcr := canRun_split ops ps1 (.lit bs :: ps2) s0 maxReq (by rwa [← hPsEq])
        have houtLen : (SimpleFmtPiece.runState ops s0 ps1).bs.length + bs.length < 2 ^ 64 := by
          rw [runState_eq]; simp only [s0, List.nil_append]
          have : SimpleFmtPiece.outBytes pieces =
              SimpleFmtPiece.outBytes ps1 ++ (bs ++ SimpleFmtPiece.outBytes ps2) := by
            rw [hPsEq, outBytes_append]; rfl
          rw [this] at hout64; simp only [List.length_append] at hout64; omega
        exact ⟨houtLen, hcr.2.2.1⟩
      · cases hSpEq
  have hCallbacks : FmtPiecesCallbacksGuardedOk vt argStk fPieces fArgs outStrPtr s0 := by
    intro pref suf p hSp hPh e hAt sCur hPrefRel fmtPtr hAl hUb
    obtain ⟨ps1, ps2, sp, hPsEq, hP1, hSpEq, _⟩ := toFmtPieces_split pieces pref suf p hSp
    have hdrop : fArgs.drop 0 =
        SimpleFmtPiece.toFmtArgs ops ps1 ++ fArgs.drop (0 + (SimpleFmtPiece.toFmtArgs ops ps1).length) := by
      have heq : fArgs = SimpleFmtPiece.toFmtArgs ops ps1 ++ SimpleFmtPiece.toFmtArgs ops (sp :: ps2) := by
        dsimp only [fArgs]; rw [hPsEq, toFmtArgs_append]
      rw [heq]; simp [List.drop_append]
    have ⟨_, hsCur⟩ := stepRel_simple_det ops fArgs ps1 0 s0 sCur false hdrop (by rwa [hP1])
    subst hsCur
    cases sp with
    | lit _ =>
      simp only [SimpleFmtPiece.toFmtPieces, List.cons.injEq, and_true] at hSpEq
      rcases hPh with rfl | ⟨_, _, _, _, _, rfl⟩ <;> cases hSpEq
    | arg valPtr fmtFn argRes argBytes =>
      simp only [SimpleFmtPiece.toFmtPieces, List.cons.injEq, and_true] at hSpEq
      have hpDef : p = .argDefault := hSpEq.symm
      subst hpDef
      have hIdx : FmtPiece.effArgIdx (fmtPiecesNextArgIdx pref 0) .argDefault =
          (SimpleFmtPiece.toFmtArgs ops ps1).length := by
        dsimp only [FmtPiece.effArgIdx]
        rw [← hP1, fmtPiecesNextArgIdx_toFmtPieces ops ps1 0, Nat.zero_add]
      rw [hIdx] at hAt
      have heEq : e = ({ valPtr := valPtr, fmtFn := fmtFn, res := argRes,
                         rel := fun s s' f => f = false ∧ s' = stringPoolStep ops s argBytes } :
                         FmtArgEntry (StringPoolFmtState B)) := by
        have hfa : fArgs = SimpleFmtPiece.toFmtArgs ops ps1 ++
            ({ valPtr := valPtr, fmtFn := fmtFn, res := argRes,
               rel := fun s s' f => f = false ∧ s' = stringPoolStep ops s argBytes } :
               FmtArgEntry (StringPoolFmtState B)) ::
            SimpleFmtPiece.toFmtArgs ops ps2 := by
          dsimp only [fArgs]; rw [hPsEq, toFmtArgs_append]; rfl
        rw [hfa, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at hAt
        exact Option.some.inj hAt.symm
      subst heEq
      have haSplit := argsOk_split ops ctx argStk outStrPtr maxReq ps1
        (.arg valPtr fmtFn argRes argBytes :: ps2) s0 (by rwa [← hPsEq])
      dsimp only [SimpleFmtPiece.argsOk] at haSplit
      have hfn := haSplit.1
      rw [AbiCallOk.def_iff]
      intro rb cap hsp hcap
      dsimp only [fmtArgRelGuardedSpec, FmtPiece.effFlags, FmtPiece.effWidth, FmtPiece.effPrec,
        vt, stringPoolFmtVtable, stringPoolRecv] at hcap ⊢
      refine Reaches.mono_pre
        (P' := (∃ₛ oldPtr : BitVec 64,
            RustVecU8AtPtr ops.Block outStrPtr (SimpleFmtPiece.runState ops s0 ps1).cap oldPtr
              (SimpleFmtPiece.runState ops s0 ps1).bs maxReq ∗
            ops.Heap (SimpleFmtPiece.runState ops s0 ps1).b) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
            ptsTo fmtPtr .full
              (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id)
                defaultFmtFlags 0#16 0#16) ∗
            ⌜false = false⌝))
        (by sep_perm) ?_
      rw [AtomSep.sepExists_sepConj_left]
      refine Reaches.exists_left fun oldPtr => ?_
      have hrun := AbiCallOk.def_iff.mp (hfn fmtPtr oldPtr hAl hUb) rb cap hsp hcap
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hrun)
      · intro pc'
        refine sepConj_mono_right _ (sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        refine pure_sepConj_elim_left fun hret => ?_
        refine sepConj_mono_right _ ?_
        refine sepConj_mono
          (Entails.trans (pure_sepConj_intro_left (formatterBytes_length _ _ _ _ _) Entails.rfl)
            (sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = 24⌝ ∗ ptsTo fmtPtr .full bs) _)) ?_
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_
          (sepExists_intro _ (stringPoolStep ops (SimpleFmtPiece.runState ops s0 ps1) argBytes))
        refine pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, hret⟩ ?_
        exact pure_sepConj_intro_left rfl Entails.rfl
      · refine Entails.trans (by sep_perm : _ ⊢
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
            ptsTo fmtPtr .full
              (formatterBytes outStrPtr (pl.atomAddr allocStringFmtVtableAtom.id)
                defaultFmtFlags 0#16 0#16) ∗
            RustVecU8AtPtr ops.Block outStrPtr (SimpleFmtPiece.runState ops s0 ps1).cap oldPtr
              (SimpleFmtPiece.runState ops s0 ps1).bs maxReq ∗
            ops.Heap (SimpleFmtPiece.runState ops s0 ps1).b) ∗ ⌜false = false⌝) ?_
        exact sepConj_elim_left _ _
  have hbase := fmt_write_pieces_guarded_atom_ok onExit pl ctx vt argStk fPieces fArgs
    outStrPtr templatePtr dqTpl argsPtr .full s0 hcode_fw hCanWrite hCallbacks
  have hTableEq : SimpleFmtPiece.argsTable argsPtr 0 pieces =
      ptsTo argsPtr .full (fmtArgsTableBytes fArgs) := by
    have h := argsTable_eq_ptsTo_fmtArgsTableBytes ops pieces argsPtr 0 (by dsimp only [fArgs] at hfArgs_lt; omega)
    simpa [Nat.mul_zero, BitVec.add_zero] using h
  refine AbiCallOk.conseq
    (spec := fmtWritePiecesGuardedSpec vt argStk fPieces fArgs outStrPtr templatePtr dqTpl argsPtr .full s0)
    (by dsimp only [fmtWriteSimplePoolSpec, fmtWritePiecesGuardedSpec, vt, stringPoolFmtVtable]; omega)
    (fun rb => ?_) (fun _ rb' => ?_) hbase
  · dsimp only [fmtWriteSimplePoolSpec, fmtWritePiecesGuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, s0, fPieces, fArgs]
    rw [fmtTemplateBytes_toFmtPieces, fmtArgsRes_toFmtArgs, ← hTableEq]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3⟩ => ?_
    refine pure_sepConj_intro_left ⟨h0, h1, h2, h3, hEvenAnd, hValid, hfArgs_lt⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
      SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
      SimpleFmtPiece.argsRes pieces ∗
      (RustVecU8AtPtr ops.Block outStrPtr estCap initPtr [] maxReq ∗ ops.Heap b)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left rfl ?_
    exact sepExists_intro
      (fun ptr => RustVecU8AtPtr ops.Block outStrPtr estCap ptr [] maxReq ∗ ops.Heap b) initPtr
  · dsimp only [fmtWriteSimplePoolSpec, fmtWritePiecesGuardedSpec, vt, stringPoolFmtVtable,
      stringPoolRecv, s0, fPieces, fArgs]
    rw [fmtTemplateBytes_toFmtPieces, fmtArgsRes_toFmtArgs, ← hTableEq]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ failed : Bool, ∃ₛ s' : StringPoolFmtState B,
        ⌜FmtWriteStepRel (stringPoolOnWrite ops) fArgs fPieces 0 s0 s' failed ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        ⌜failed = false⌝ ∗
        ∃ₛ outPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap outPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
      (ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
        SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
        SimpleFmtPiece.argsRes pieces)) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun failed => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun s' => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜FmtWriteStepRel (stringPoolOnWrite ops) fArgs fPieces 0 s0 s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      (⌜failed = false⌝ ∗
        (∃ₛ outPtr : BitVec 64,
          RustVecU8AtPtr ops.Block outStrPtr s'.cap outPtr s'.bs maxReq ∗ ops.Heap s'.b) ∗
        ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
        SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
        SimpleFmtPiece.argsRes pieces)) ?_
    refine pure_sepConj_elim_left fun ⟨hStep, hRet⟩ => ?_
    have ⟨hFail, hs'⟩ := stepRel_simple_det ops fArgs pieces 0 s0 s' failed (by simp [fArgs]) hStep
    subst hFail; subst hs'
    rw [runState_eq]
    simp only [s0, List.length_nil, List.nil_append]
    refine pure_sepConj_elim_left fun _ => ?_
    refine pure_sepConj_intro_left hRet ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_mono fun outPtr => ?_
    sep_perm

/-- Symbol-level finite-budget `core::fmt::write` proof for any `SimpleFmtPiece` sequence. -/
theorem fmt_write_simple_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (outStrPtr initPtr templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac)
    (estCap : Nat) (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan : SimpleFmtPiece.canRun ops b estCap 0 maxReq pieces)
    (hargs : SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq b estCap [] pieces)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx
      (fmtWriteSimplePoolSpec ops argStk outStrPtr initPtr templatePtr argsPtr dqTpl
        estCap b pieces maxReq) := by
  rw [hsym_fw]
  exact fmt_write_simple_pool_atom_ok ops hws argStk outStrPtr initPtr templatePtr argsPtr dqTpl
    estCap b pieces maxReq hpieces_lt hargs_even hout64 hcan hargs hcode_fw

/-- ProofLib V2 `FnSpecAt` lift of `fmt_write_simple_pool_sym_ok`. -/
theorem fmt_write_simple_pool_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (outStrPtr initPtr templatePtr argsPtr : BitVec 64) (dqTpl : Dfrac)
    (estCap : Nat) (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan : SimpleFmtPiece.canRun ops b estCap 0 maxReq pieces)
    (hargs : SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq b estCap [] pieces)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      (CallSpec.ofAbiSpec (CallSig.c 4 1)
        (fmtWriteSimplePoolSpec ops argStk outStrPtr initPtr templatePtr argsPtr dqTpl
          estCap b pieces maxReq)) :=
  fnSpecAt_of_abiCallOk_c 4 1
    (fmt_write_simple_pool_sym_ok ops hws argStk outStrPtr initPtr templatePtr argsPtr dqTpl
      estCap b pieces maxReq hpieces_lt hargs_even hout64 hcan hargs hsym_fw hcode_fw)

/-! ## 4. End-to-End `alloc::fmt::format::format_inner` Over `SimpleFmtPiece` -/

/-- Placement-generic, pool-polymorphic `alloc::fmt::format::format_inner` specification for any
    `SimpleFmtPiece` template (`x0 = templatePtr`, `x1 = argsPtr`, `x8 = sretPtr`). -/
@[expose] def formatInnerSimplePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (argStk : Nat)
    (templatePtr argsPtr sretPtr : BitVec 64) (dqTpl : Dfrac)
    (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 96 + Nat.max ops.allocStackNeed (112 + Nat.max argStk (stringPoolWriteStackNeed ops))
  pre := fun rb =>
    ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr⌝ ∗
    ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
    ops.Heap b ∗
    SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
    SimpleFmtPiece.argsRes pieces ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    let estCap := SimpleFmtPiece.estCap pieces
    let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
    let outCap := SimpleFmtPiece.runCap estCap 0 pieces
    let bOut := SimpleFmtPiece.runBudget ops bInit estCap 0 pieces
    ∃ₛ outPtr : BitVec 64,
      RustVecU8AtPtr ops.Block sretPtr outCap outPtr (SimpleFmtPiece.outBytes pieces) maxReq ∗
      ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
      ops.Heap bOut ∗
      SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
      SimpleFmtPiece.argsRes pieces

#derive_abi_frames formatInnerSimplePoolSpec

/-- Placement-generic end-to-end `alloc::fmt::format::format_inner` driver over `SimpleFmtPiece`
    and `RawVecPoolOps`, lowered directly to ProofLib V5 `format_inner_atom_ok`. -/
theorem format_inner_simple_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (templatePtr argsPtr sretPtr : BitVec 64) (dqTpl : Dfrac)
    (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (htpl_ub : templatePtr.toNat + (SimpleFmtPiece.tplBytes pieces).length ≤ 2 ^ 64)
    (hest_max : SimpleFmtPiece.estCap pieces ≤ maxReq)
    (hest_62 : SimpleFmtPiece.estCap pieces ≤ 2 ^ 62)
    (hcan_alloc : 0 < SimpleFmtPiece.estCap pieces → ops.CanAlloc b (SimpleFmtPiece.estCap pieces) 1)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_ub : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      SimpleFmtPiece.canRun ops bInit estCap 0 maxReq pieces)
    (hargs :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      ∀ outStrPtr : BitVec 64,
        outStrPtr ≠ 0#64 → outStrPtr.toNat % 8 = 0 → outStrPtr.toNat + 24 ≤ 2 ^ 64 →
        SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq bInit estCap [] pieces)
    (hcode_fi : ctx ⊢ CodeAtomLoaded
      rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hven_fi : ∀ off ∈ [0xe8, 0xf8, 0x124, 0x174, 0x188, 0x1a4, 0x1ac],
      pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id off = none)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
      ctx
      (formatInnerSimplePoolSpec ops argStk templatePtr argsPtr sretPtr dqTpl b pieces maxReq) := by
  let estCap := SimpleFmtPiece.estCap pieces
  let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
  let outCap := SimpleFmtPiece.runCap estCap 0 pieces
  let bOut := SimpleFmtPiece.runBudget ops bInit estCap 0 pieces
  let fwStk := 112 + Nat.max argStk (stringPoolWriteStackNeed ops)
  let extraPre (tPtr aPtr : BitVec 64) : SepProp :=
    ⌜tPtr = templatePtr ∧ aPtr = argsPtr⌝ ∗
    SimpleFmtPiece.argsTable argsPtr 0 pieces ∗ SimpleFmtPiece.argsRes pieces
  let extraPost (_ _ : BitVec 64) (_ : B) : SepProp :=
    SimpleFmtPiece.argsTable argsPtr 0 pieces ∗ SimpleFmtPiece.argsRes pieces
  have hlits := canRun_lits_valid ops pieces bInit estCap 0 maxReq hcan
  have hestEq : formatInnerEstCap (SimpleFmtPiece.tplBytes pieces) argsPtr = some estCap :=
    formatInnerEstCap_simple pieces argsPtr hargs_even hlits
  have hbase := format_inner_dep_atom_ok ops fwStk dqTpl (SimpleFmtPiece.tplBytes pieces) estCap b
    extraPre (SimpleFmtPiece.outBytes pieces)
    (fun cap _ b' => cap = outCap ∧ b' = bOut)
    extraPost maxReq hws.hops_ctx hcode_fi hven_fi
    (fun tPtr aPtr outStrPtr initPtr _ _ hnz hal hub => by
      by_cases hEq : tPtr = templatePtr ∧ aPtr = argsPtr
      · rcases hEq with ⟨htEq, haEq⟩; subst tPtr; subst aPtr
        have hfw := fmt_write_simple_pool_sym_ok ops hws argStk outStrPtr initPtr templatePtr
          argsPtr dqTpl estCap bInit pieces maxReq hpieces_lt hargs_even hout64 hcan
          (hargs outStrPtr hnz hal hub) hsym_fw hcode_fw
        refine AbiCallOk.conseq
          (spec := fmtWriteSimplePoolSpec ops argStk outStrPtr initPtr templatePtr argsPtr dqTpl
            estCap bInit pieces maxReq)
          (by dsimp only [formatInnerFmtWriteSpec, fmtWriteSimplePoolSpec, fwStk]; omega)
          (fun rb => ?_) (fun _ rb' => ?_) hfw
        · dsimp only [formatInnerFmtWriteSpec, fmtWriteSimplePoolSpec, extraPre, bInit]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜templatePtr = templatePtr ∧ argsPtr = argsPtr⌝ ∗
            (⌜rb.x0 = outStrPtr ∧ rb.x1 = pl.atomAddr allocStringFmtVtableAtom.id ∧
                rb.x2 = templatePtr ∧ rb.x3 = argsPtr⌝ ∗
              RustVecU8AtPtr ops.Block outStrPtr estCap initPtr [] maxReq ∗
              ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
              ops.Heap (if 0 < estCap then ops.afterAlloc b estCap else b) ∗
              SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
              SimpleFmtPiece.argsRes pieces)) ?_
          exact pure_sepConj_elim_left fun _ => Entails.rfl
        · dsimp only [formatInnerFmtWriteSpec, fmtWriteSimplePoolSpec, extraPost, outCap, bOut]
          refine pure_sepConj_elim_left fun hret => ?_
          refine pure_sepConj_intro_left hret ?_
          refine sepExists_elim fun outPtr => ?_
          refine Entails.trans ?_
            (sepExists_intro (fun c => ∃ₛ p : BitVec 64, ∃ₛ b' : B,
              ⌜c = outCap ∧ b' = bOut⌝ ∗
              RustVecU8AtPtr ops.Block outStrPtr c p (SimpleFmtPiece.outBytes pieces) maxReq ∗
              ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
              ops.Heap b' ∗
              SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
              SimpleFmtPiece.argsRes pieces) outCap)
          refine Entails.trans ?_
            (sepExists_intro (fun p => ∃ₛ b' : B,
              ⌜outCap = outCap ∧ b' = bOut⌝ ∗
              RustVecU8AtPtr ops.Block outStrPtr outCap p (SimpleFmtPiece.outBytes pieces) maxReq ∗
              ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
              ops.Heap b' ∗
              SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
              SimpleFmtPiece.argsRes pieces) outPtr)
          refine Entails.trans ?_
            (sepExists_intro (fun b' =>
              ⌜outCap = outCap ∧ b' = bOut⌝ ∗
              RustVecU8AtPtr ops.Block outStrPtr outCap outPtr (SimpleFmtPiece.outBytes pieces) maxReq ∗
              ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
              ops.Heap b' ∗
              SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
              SimpleFmtPiece.argsRes pieces) bOut)
          refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
          sep_perm
      · rw [AbiCallOk.def_iff]
        intro rb cap _ _
        dsimp only [formatInnerFmtWriteSpec, extraPre]
        refine Reaches.mono_pre (P' := ⌜tPtr = templatePtr ∧ aPtr = argsPtr⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun h => False.elim (hEq h)))
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [formatInnerSimplePoolSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = templatePtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
        ops.Heap b ∗
        SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
        SimpleFmtPiece.argsRes pieces ∗
        ptsToUninit sretPtr 24))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
  have hread : (CallSig.sret 2 (96 + ops.allocStackNeed.max fwStk) .sysv).readArgs rb =
      [.gpr rb.x8, .gpr rb.x0, .gpr rb.x1] := rfl
  have hrun := AbiCallOk.def_iff.mp hbase rb cap hsp hcap
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hrun)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [formatInnerPoolDepSpec, CallSpec.toAbiSpec, CallSpec.sret2, extraPost]
    rw [hread]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hx0, hx8]
    refine sepExists_elim fun capOut => sepExists_elim fun outPtr => sepExists_elim fun b' => ?_
    refine pure_sepConj_elim_left fun ⟨hCapEq, hBEq⟩ => ?_
    subst hCapEq; subst hBEq
    refine Entails.trans ?_
      (sepExists_intro (fun outPtr =>
        RustVecU8AtPtr ops.Block sretPtr (SimpleFmtPiece.runCap (SimpleFmtPiece.estCap pieces) 0 pieces)
          outPtr (SimpleFmtPiece.outBytes pieces) maxReq ∗
        ptsTo templatePtr dqTpl (SimpleFmtPiece.tplBytes pieces) ∗
        ops.Heap (SimpleFmtPiece.runBudget ops
          (if 0 < SimpleFmtPiece.estCap pieces then ops.afterAlloc b (SimpleFmtPiece.estCap pieces) else b)
          (SimpleFmtPiece.estCap pieces) 0 pieces) ∗
        SimpleFmtPiece.argsTable argsPtr 0 pieces ∗
        SimpleFmtPiece.argsRes pieces) outPtr)
    sep_perm
  · dsimp only [formatInnerPoolDepSpec, CallSpec.toAbiSpec, CallSpec.sret2, extraPre]
    rw [hread]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hx0, hx1, hx8]
    refine Entails.trans (pure_sepConj_intro_left
      (φ := sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        templatePtr.toNat + (SimpleFmtPiece.tplBytes pieces).length ≤ 2 ^ 64 ∧
        formatInnerEstCap (SimpleFmtPiece.tplBytes pieces) argsPtr = some estCap ∧
        estCap ≤ maxReq ∧ estCap ≤ 2 ^ 62 ∧ (0 < estCap → ops.CanAlloc b estCap 1))
      ⟨hsret_nz, hsret_al, hsret_ub, htpl_ub, hestEq, hest_max, hest_62, hcan_alloc⟩ Entails.rfl) ?_
    refine Entails.trans (pure_sepConj_intro_left
      (φ := templatePtr = templatePtr ∧ argsPtr = argsPtr) ⟨rfl, rfl⟩ Entails.rfl) ?_
    sep_perm

/-- Symbol-level end-to-end `alloc::fmt::format::format_inner` driver over `SimpleFmtPiece`
    and `RawVecPoolOps`. -/
theorem format_inner_simple_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (templatePtr argsPtr sretPtr : BitVec 64) (dqTpl : Dfrac)
    (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (htpl_ub : templatePtr.toNat + (SimpleFmtPiece.tplBytes pieces).length ≤ 2 ^ 64)
    (hest_max : SimpleFmtPiece.estCap pieces ≤ maxReq)
    (hest_62 : SimpleFmtPiece.estCap pieces ≤ 2 ^ 62)
    (hcan_alloc : 0 < SimpleFmtPiece.estCap pieces → ops.CanAlloc b (SimpleFmtPiece.estCap pieces) 1)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_ub : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      SimpleFmtPiece.canRun ops bInit estCap 0 maxReq pieces)
    (hargs :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      ∀ outStrPtr : BitVec 64,
        outStrPtr ≠ 0#64 → outStrPtr.toNat % 8 = 0 → outStrPtr.toNat + 24 ≤ 2 ^ 64 →
        SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq bInit estCap [] pieces)
    (hsym_fi : pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" =
      pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
    (hcode_fi : ctx ⊢ CodeAtomLoaded
      rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hven_fi : ∀ off ∈ [0xe8, 0xf8, 0x124, 0x174, 0x188, 0x1a4, 0x1ac],
      pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id off = none)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner")
      ctx
      (formatInnerSimplePoolSpec ops argStk templatePtr argsPtr sretPtr dqTpl b pieces maxReq) := by
  rw [hsym_fi]
  exact format_inner_simple_pool_atom_ok ops hws argStk templatePtr argsPtr sretPtr dqTpl b pieces
    maxReq htpl_ub hest_max hest_62 hcan_alloc hpieces_lt hargs_even hsret_nz hsret_al hsret_ub
    hout64 hcan hargs hcode_fi hven_fi hsym_fw hcode_fw

/-- ProofLib V2 `FnSpecAt` lift of `format_inner_simple_pool_sym_ok`. -/
theorem format_inner_simple_pool_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (hws : AllocStringWriteStrCtx ops ctx)
    (argStk : Nat) (templatePtr argsPtr sretPtr : BitVec 64) (dqTpl : Dfrac)
    (b : B) (pieces : List SimpleFmtPiece)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (htpl_ub : templatePtr.toNat + (SimpleFmtPiece.tplBytes pieces).length ≤ 2 ^ 64)
    (hest_max : SimpleFmtPiece.estCap pieces ≤ maxReq)
    (hest_62 : SimpleFmtPiece.estCap pieces ≤ 2 ^ 62)
    (hcan_alloc : 0 < SimpleFmtPiece.estCap pieces → ops.CanAlloc b (SimpleFmtPiece.estCap pieces) 1)
    (hpieces_lt : pieces.length < 2 ^ 60)
    (hargs_even : argsPtr.getLsbD 0 = false)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_ub : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hout64 : (SimpleFmtPiece.outBytes pieces).length < 2 ^ 64)
    (hcan :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      SimpleFmtPiece.canRun ops bInit estCap 0 maxReq pieces)
    (hargs :
      let estCap := SimpleFmtPiece.estCap pieces
      let bInit := if 0 < estCap then ops.afterAlloc b estCap else b
      ∀ outStrPtr : BitVec 64,
        outStrPtr ≠ 0#64 → outStrPtr.toNat % 8 = 0 → outStrPtr.toNat + 24 ≤ 2 ^ 64 →
        SimpleFmtPiece.argsOk ops ctx argStk outStrPtr maxReq bInit estCap [] pieces)
    (hsym_fi : pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" =
      pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
    (hcode_fi : ctx ⊢ CodeAtomLoaded
      rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hven_fi : ∀ off ∈ [0xe8, 0xf8, 0x124, 0x174, 0x188, 0x1a4, 0x1ac],
      pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id off = none)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner")
      (CallSpec.ofAbiSpec (CallSig.sret 2)
        (formatInnerSimplePoolSpec ops argStk templatePtr argsPtr sretPtr dqTpl b pieces maxReq)) :=
  fnSpecAt_of_abiCallOk_sret 2
    (format_inner_simple_pool_sym_ok ops hws argStk templatePtr argsPtr sretPtr dqTpl b pieces
      maxReq htpl_ub hest_max hest_62 hcan_alloc hpieces_lt hargs_even hsret_nz hsret_al hsret_ub
      hout64 hcan hargs hsym_fi hcode_fi hven_fi hsym_fw hcode_fw)

end

end VerifiedLibraries.RustStd
