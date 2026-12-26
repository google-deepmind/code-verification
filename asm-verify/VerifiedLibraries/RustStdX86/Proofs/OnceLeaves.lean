/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Program.Tiers
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Generated.RustStdX86OnceCerts
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras

/-!
# Cold `OnceLock::initialize` & `Once::call` Proofs (`VerifiedLibraries.RustStdX86.Proofs.OnceLeaves`)

Placement-generic proofs closing cold initialization from initial `.data` (`Once = 3`,
`INCOMPLETE`) to `Once = 0` (`COMPLETE`) for `std::io::stdio::stdin::INSTANCE`,
`std::io::stdio::STDOUT`, and `std::rt::cleanup::CLEANUP`:
- ProofLib V5 (`X86AtomCert`) proofs for `stdin` / `stdout` / `cleanup` `OnceLock` init closures
  and cold-or-warm `std::io::stdio::{stdin,stdout}`.
- Placement-generic machine proofs for `std::sys::sync::once::futex::Once::call` (both
  `ignore_poisoning = true` and `ignore_poisoning = false` from `Once = 3` to `Once = 0`) and
  `OnceLock::initialize` (`stdin`, `stdout`, and `cleanup` instantiations).
- Turnkey end-to-end `stdin_cold_end_to_end_fnSpecAt` and `stdout_cold_end_to_end_fnSpecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open VerifiedLibraries.RustStdX86.Generated.RustStdX86OnceCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6 :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem bupd_bind {P Q R : X86.SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) :
    P ⊢ |==> R := by
  have h := X86.Entails.trans h1 (X86.bupd_mono h2)
  rwa [X86.bupd_trans] at h

private theorem gotSlot_bytes_eq {pl : LinkPlacement} {sym : String} {addr : BitVec 64}
    (hEq : pl.targetBase (.sym sym false) = addr) :
    AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
  rw [hEq]; rfl

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

private theorem checkInsnStream_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (cc : CallConv X86Loc) (curOff : BitVec 64) (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) :
    checkInsnStream { cert with stackNeed := s } lm cc curOff m depth fs remOps term stream =
      checkInsnStream cert lm cc curOff m depth fs remOps term stream := by
  induction stream generalizing curOff m depth fs remOps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; unfold checkInsnStream
      have hF : (fun a b c d e => checkInsnStream { cert with stackNeed := s } lm cc a b c d e term rest) =
          (fun a b c d e => checkInsnStream cert lm cc a b c d e term rest) := by
        funext a b c d e; exact ih a b c d e
      rw [hF]; rfl

private theorem checkZipIdx_congr {α β : Type} {f g : α → Nat → β → Bool}
    (h : ∀ a i b, f a i b = g a i b) :
    ∀ (idx : Nat) (l1 : List α) (l2 : List β),
      ProofLib.V4.L1.ListForall2.checkZipIdx f idx l1 l2 =
      ProofLib.V4.L1.ListForall2.checkZipIdx g idx l1 l2
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | idx, x :: xs, y :: ys => by
      simp only [ProofLib.V4.L1.ListForall2.checkZipIdx, h, checkZipIdx_congr h (idx + 1) xs ys]

public section

/-- `checkX86AtomCert` is monotone in `cert.stackNeed` (raise stack budget without re-running `decide`). -/
theorem checkX86AtomCert_mono_stackNeed {cert : X86AtomCert} {lm : LeakModel} {s : Nat}
    (hChk : checkX86AtomCert cert lm = true) (hle : cert.stackNeed ≤ s) :
    checkX86AtomCert { cert with stackNeed := s } lm = true := by
  unfold checkX86AtomCert ProofLib.V4.L1.checkL0L1 at hChk ⊢
  simp only [Bool.and_eq_true] at hChk ⊢
  refine ⟨?_, ?_⟩
  · have hHdr := hChk.1; dsimp only [x86AtomCheckData, checkX86AtomCertHeader] at hHdr ⊢
    cases hcc : x86CertCallConvTable.lookup cert.ccId with
    | none => simp [hcc] at hHdr
    | some _ =>
        simp only [hcc, Bool.and_eq_true, decide_eq_true_eq] at hHdr ⊢
        rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, Nat.le_trans h4 hle⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  · rw [checkZipIdx_congr (g := fun mb idx blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn idx mb blk)
      (fun _ _ _ => by dsimp only [x86AtomCheckData, checkX86Block]; cases x86CertCallConvTable.lookup cert.ccId with
        | none => rfl | some _ => simp only [checkInsnStream_with_stackNeed]; rfl)]
    exact hChk.2

/-- Symbol name for `core::option::unwrap_failed`. -/
abbrev optionUnwrapFailedSym : String :=
  "_RNvNtCs9L9tuJX2du2_4core6option13unwrap_failed"

/-- Initialized 41-byte `Mutex<BufReader<StdinRaw>>` payload inside `stdin::INSTANCE` (`+0..+0x29`):
    unlocked mutex (`+0 = 0#32`), unpoisoned (`+4 = 0#8`), `bufPtr` (`+8`), `cap = 8192` (`+0x10`),
    `pos = 0` (`+0x18`), `filled = 0` (`+0x20`), `initialized = 0` (`+0x28`). -/
@[expose] def stdinMutexInitFields (base bufPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU32 base .full 0#32 ∗
  X86.ptsTo (base + 4#64) .full [0#8] ∗
  X86.ptsToU64 (base + 8#64) .full bufPtr ∗
  X86.ptsToU64 (base + 0x10#64) .full 0x2000#64 ∗
  X86.ptsToU64 (base + 0x18#64) .full 0#64 ∗
  X86.ptsToU64 (base + 0x20#64) .full 0#64 ∗
  X86.ptsTo (base + 0x28#64) .full [0#8]

/-- Uninitialized 41-byte `Mutex<BufReader<StdinRaw>>` payload slots inside `stdin::INSTANCE`
    prior to `OnceLock::initialize`. -/
@[expose] def stdinMutexUninitFields (base : BitVec 64) : X86.SepProp :=
  X86.ptsToUninit base 4 ∗
  X86.ptsToUninit (base + 4#64) 1 ∗
  X86.ptsToUninit (base + 8#64) 8 ∗
  X86.ptsToUninit (base + 0x10#64) 8 ∗
  X86.ptsToUninit (base + 0x18#64) 16 ∗
  X86.ptsToUninit (base + 0x28#64) 1

/-- Initialized 49-byte `ReentrantLock<RefCell<LineWriter<StdoutRaw>>>` payload inside `STDOUT`
    (`+0..+0x31`): unlocked reentrant lock (`owner = 0`, `futex = 0`, `count = 0`),
    `RefCell.borrow = 0`, `BufWriter(cap, bufPtr, len = 0, panicked = 0)`. -/
@[expose] def stdoutLockInitFields (base cap bufPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 base .full 0#64 ∗
  X86.ptsToU32 (base + 8#64) .full 0#32 ∗
  X86.ptsToU32 (base + 0xc#64) .full 0#32 ∗
  X86.ptsToU64 (base + 0x10#64) .full 0#64 ∗
  X86.ptsToU64 (base + 0x18#64) .full cap ∗
  X86.ptsToU64 (base + 0x20#64) .full bufPtr ∗
  X86.ptsToU64 (base + 0x28#64) .full 0#64 ∗
  X86.ptsTo (base + 0x30#64) .full [0#8]

/-- Uninitialized 49-byte `ReentrantLock<RefCell<LineWriter<StdoutRaw>>>` payload slots inside
    `STDOUT` prior to `OnceLock::initialize`. -/
@[expose] def stdoutLockUninitFields (base : BitVec 64) : X86.SepProp :=
  X86.ptsToUninit base 16 ∗
  X86.ptsToUninit (base + 0x10#64) 8 ∗
  X86.ptsToUninit (base + 0x18#64) 8 ∗
  X86.ptsToUninit (base + 0x20#64) 8 ∗
  X86.ptsToUninit (base + 0x28#64) 8 ∗
  X86.ptsToUninit (base + 0x30#64) 1

/-- Convert `RWDataAtomInit stdin::INSTANCE` (56 bytes, `Once = 3` at `+0x30`) into
    `stdinMutexUninitFields ∗ ptsToU32 (+0x30) 3 ∗ pad`. -/
theorem rwDataInit_stdin_split (pl : LinkPlacement) :
    RWDataAtomInit rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ⊢
      |==> (stdinMutexUninitFields (stdinInstanceAddr pl) ∗
            X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 3#32 ∗
            X86.ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
            X86.ptsTo (stdinInstanceAddr pl + 0x29#64) .full
              [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (stdinInstanceAddr pl + 0x34#64) .full [0#8, 0#8, 0#8, 0#8]) := by
  unfold RWDataAtomInit AtomSep.ObjLink.RWDataAtomInitG stdinMutexUninitFields stdinInstanceAddr
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hReal => ?_
  rw [dataAtomRealizesSlice_noRelocs_eq hReal rfl rfl]
  change X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId) .full
    rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom.bytes ⊢ _
  have hCat : rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom.bytes =
      [0#8, 0#8, 0#8, 0#8] ++ [0#8] ++ [0#8, 0#8, 0#8] ++
      List.replicate 8 0#8 ++ List.replicate 8 0#8 ++ List.replicate 16 0#8 ++
      [0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
      AsmCore.leBytes32 3#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
  rw [hCat]
  simp only [List.append_assoc]
  repeat' rw [X86.ptsTo_append (by decide)]
  simp only [List.length_cons, List.length_nil, List.length_replicate,
    show (AsmCore.leBytes32 3#32).length = 4 from rfl, BitVec.add_assoc]
  -- Convert the payload slices to ptsToUninit
  have hU4 : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId) .full
      [0#8, 0#8, 0#8, 0#8] ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId) 4 :=
    X86.ptsTo_to_uninit _ _
  have hU1a : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 4#64) .full
      [0#8] ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 4#64) 1 :=
    X86.ptsTo_to_uninit _ _
  have hU8a : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 8#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 8#64) 8 := by
    simpa using X86.ptsTo_to_uninit
      (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 8#64)
      (List.replicate 8 0#8)
  have hU8b : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x10#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x10#64) 8 := by
    simpa using X86.ptsTo_to_uninit
      (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x10#64)
      (List.replicate 8 0#8)
  have hU16 : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x18#64) .full
      (List.replicate 16 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x18#64) 16 := by
    simpa using X86.ptsTo_to_uninit
      (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x18#64)
      (List.replicate 16 0#8)
  have hU1b : X86.ptsTo (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x28#64) .full
      [0#8] ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId + 0x28#64) 1 :=
    X86.ptsTo_to_uninit _ _
  simp only [show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    show (8#64 : BitVec 64) + 8#64 = 0x10#64 from rfl]
  -- Combine all six bupd transitions cleanly
  have hStep : ∀ (A B C D : X86.SepProp), (A ⊢ |==> B) → (B ∗ C ⊢ |==> D) → (A ∗ C ⊢ |==> D) :=
    fun _ _ C _ h1 h2 => bupd_bind (X86.Entails.trans (X86.sepConj_mono_left C h1) (X86.bupd_frame_r _ C)) h2
  refine hStep _ _ _ _ hU4 ?_
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU1a ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU8a ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU8b ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU16 ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU1b ?_)
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  unfold X86.ptsToU32; sep_perm

/-- Convert `RWDataAtomInit STDOUT` (64 bytes, `Once = 3` at `+0x38`) into
    `stdoutLockUninitFields ∗ ptsToU32 (+0x38) 3 ∗ pad`. -/
theorem rwDataInit_stdout_split (pl : LinkPlacement) :
    RWDataAtomInit rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ⊢
      |==> (stdoutLockUninitFields (stdoutGlobalAddr pl) ∗
            X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full
              [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8]) := by
  unfold RWDataAtomInit AtomSep.ObjLink.RWDataAtomInitG stdoutLockUninitFields stdoutGlobalAddr
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hReal => ?_
  rw [dataAtomRealizesSlice_noRelocs_eq hReal rfl rfl]
  change X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId) .full
    rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom.bytes ⊢ _
  have hCat : rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom.bytes =
      List.replicate 16 0#8 ++ List.replicate 8 0#8 ++ List.replicate 8 0#8 ++
      List.replicate 8 0#8 ++ List.replicate 8 0#8 ++ [0#8] ++
      [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
      AsmCore.leBytes32 3#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
  rw [hCat]
  simp only [List.append_assoc]
  repeat' rw [X86.ptsTo_append (by decide)]
  simp only [List.length_cons, List.length_nil, List.length_replicate,
    show (AsmCore.leBytes32 3#32).length = 4 from rfl, BitVec.add_assoc,
    show (16#64 : BitVec 64) + 8#64 = 0x18#64 from rfl,
    show (0x18#64 : BitVec 64) + 8#64 = 0x20#64 from rfl,
    show (0x20#64 : BitVec 64) + 8#64 = 0x28#64 from rfl,
    show (0x28#64 : BitVec 64) + 8#64 = 0x30#64 from rfl,
    show (0x30#64 : BitVec 64) + 1#64 = 0x31#64 from rfl,
    show (0x31#64 : BitVec 64) + 7#64 = 0x38#64 from rfl,
    show (0x38#64 : BitVec 64) + 4#64 = 0x3c#64 from rfl]
  have hU0 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId) .full
      (List.replicate 16 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId) 16 := by
    simpa using X86.ptsTo_to_uninit (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId) (List.replicate 16 0#8)
  have hU10 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x10#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x10#64) 8 := by
    simpa using X86.ptsTo_to_uninit (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x10#64) (List.replicate 8 0#8)
  have hU18 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x18#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x18#64) 8 := by
    simpa using X86.ptsTo_to_uninit (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x18#64) (List.replicate 8 0#8)
  have hU20 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x20#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x20#64) 8 := by
    simpa using X86.ptsTo_to_uninit (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x20#64) (List.replicate 8 0#8)
  have hU28 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x28#64) .full
      (List.replicate 8 0#8) ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x28#64) 8 := by
    simpa using X86.ptsTo_to_uninit (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x28#64) (List.replicate 8 0#8)
  have hU30 : X86.ptsTo (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x30#64) .full
      [0#8] ⊢ |==> X86.ptsToUninit
        (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId + 0x30#64) 1 :=
    X86.ptsTo_to_uninit _ _
  have hStep : ∀ (A B C D : X86.SepProp), (A ⊢ |==> B) → (B ∗ C ⊢ |==> D) → (A ∗ C ⊢ |==> D) :=
    fun _ _ C _ h1 h2 => bupd_bind (X86.Entails.trans (X86.sepConj_mono_left C h1) (X86.bupd_frame_r _ C)) h2
  refine hStep _ _ _ _ hU0 ?_
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU10 ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU18 ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU20 ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU28 ?_)
  refine X86.Entails.trans (by sep_perm) (hStep _ _ _ _ hU30 ?_)
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  unfold X86.ptsToU32; sep_perm

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Lifted `OnceLock` Init Closures (`stdin`, `stdout`, `cleanup`)
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for the `stdin::INSTANCE` `OnceLock` initialization closure:
    reads `slotPtr := [argPtr]`, `target := [slotPtr] ≠ 0`, zeroes `[slotPtr]`, allocates an
    8192-byte buffer via `__rust_alloc`, and initializes `stdinMutexInitFields target bufPtr`
    for an existentially returned `bufPtr`. -/
@[expose] def stdinInitClosureFnSpec (argPtr slotPtr target : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = argPtr ∧ target ≠ 0#64⌝ ∗
          X86.ptsToU64 argPtr .full slotPtr ∗
          X86.ptsToU64 slotPtr .full target ∗
          stdinMutexUninitFields target ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 argPtr .full slotPtr ∗
        X86.ptsToU64 slotPtr .full 0#64 ∗
        (∃ₛ bufPtr : BitVec 64,
          stdinMutexInitFields target bufPtr ∗ Q bufPtr) }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of the `stdin::INSTANCE` `OnceLock` init closure. -/
theorem stdinInitClosure_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (argPtr slotPtr target : BitVec 64) (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (shimStackNeed allocStackNeed : Nat)
    (stackNeed : Nat := max 256 (max (shimStackNeed + 48) (allocStackNeed + 48)))
    (hStackMin : 256 ≤ stackNeed)
    (hShimStack : shimStackNeed + 48 ≤ stackNeed)
    (hAllocStack : allocStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 8192 P Q allocStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtomId)
      ctx (stdinInitClosureFnSpec argPtr slotPtr target P Q stackNeed tls) := by
  let cert := { rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert_ok
      hStackMin
  let shimRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := fun _ => X86.emp
      post := fun _ rets => match rets with | [_, _] => X86.emp | _ => ⌜False⌝ }
  let allocRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := (rustAllocBytesOkFnSpec 8192 P Q allocStackNeed tls).spec.pre
      post := fun args rets =>
        match rets with
        | [r0, _] => (rustAllocBytesOkFnSpec 8192 P Q allocStackNeed tls).spec.post args [r0]
        | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtomId
        else if s = 1 then pl.symAddr rustNoAllocShimSym
        else if s = 2 then pl.symAddr rustAllocSym
        else if s = 3 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_83AtomId
        else if s = 4 then pl.symAddr optionUnwrapFailedSym
        else pl.symAddr rawVecHandleErrorSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6Ret2 ∧ sp = shimRet2Spec) ∨
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ sp = allocRet2Spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed else if s = 1 then shimStackNeed else if s = 2 then allocStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl hShim
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl hAlloc
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6 hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact ⟨hShimDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hAllocDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hUnwrapDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hErrDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustNoAllocShimSym)
                (addr := envCtx.symAddr 1) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustNoAllocShimSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustNoAllocShimSym false))) := hShimGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustAllocSym)
                (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustAllocSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustAllocSym false))) := hAllocGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := optionUnwrapFailedSym)
                (addr := envCtx.symAddr 4) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym optionUnwrapFailedSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym optionUnwrapFailedSym false))) := hUnwrapGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rawVecHandleErrorSym)
                (addr := envCtx.symAddr 5) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rawVecHandleErrorSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rawVecHandleErrorSym false))) := hErrGot
              rwa [hB] at hG
          calleeStacks := fun c hc => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl <;>
              (simp [env, cert,
                rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert]; omega)
          dataRefAddrs := fun d hd => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert,
              List.mem_singleton] at hd
            subst hd
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcCert,
              List.mem_singleton] at hd
            subst hd; simp at hGot
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [stdinInitClosureFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, hTargetNe⟩ => ?_
    rcases h0.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : cert.toMidFn.fn.allocas = [{ size := 8, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 argPtr .full slotPtr ∗
             X86.ptsToU64 slotPtr .full target ∗
             stdinMutexUninitFields target ∗ P) ∗
            (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 argPtr .full slotPtr ∗ X86.ptsToU64 slotPtr .full target ∗
        stdinMutexUninitFields target ∗ P ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    unfold stdinMutexUninitFields X86.ptsToU64
    prog_steps
    rename_i slotVal hSlotTy
    have hTgtEqFalse : (target == 0#64) = false := beq_eq_false_iff_ne.mpr hTargetNe
    rw [hTgtEqFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6Ret2) (spec := shimRet2Spec)
      (F := X86.ptsTo argPtr .full (AsmCore.leBytes64 slotPtr) ∗
            X86.ptsTo slotPtr .full (AsmCore.leBytes64 0#64) ∗
            X86.ptsToUninit target 4 ∗ X86.ptsToUninit (target + 4#64) 1 ∗
            X86.ptsToUninit (target + 8#64) 8 ∗ X86.ptsToUninit (target + 0x10#64) 8 ∗
            X86.ptsToUninit (target + 0x18#64) 16 ∗ X86.ptsToUninit (target + 0x28#64) 1 ∗
            P ∗ X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · change _ ⊢ (X86.emp ∗ _); rw [X86.emp_sepConj]; sep_perm
    · intro retsShim
      change (_ ∗ _) ⊢ _; dsimp only [shimRet2Spec]
      match retsShim with
      | [_, _] =>
        rw [X86.emp_sepConj]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 2) (cc := ccSysv6Ret2) (spec := allocRet2Spec)
          (F := X86.ptsTo argPtr .full (AsmCore.leBytes64 slotPtr) ∗
                X86.ptsTo slotPtr .full (AsmCore.leBytes64 0#64) ∗
                X86.ptsToUninit target 4 ∗ X86.ptsToUninit (target + 4#64) 1 ∗
                X86.ptsToUninit (target + 8#64) 8 ∗ X86.ptsToUninit (target + 0x10#64) 8 ∗
                X86.ptsToUninit (target + 0x18#64) 16 ∗ X86.ptsToUninit (target + 0x28#64) 1 ∗
                X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [allocRet2Spec, rustAllocBytesOkFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
          exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl)
        · intro retsAlloc
          change (_ ∗ _) ⊢ _; dsimp only [allocRet2Spec, rustAllocBytesOkFnSpec]
          match retsAlloc with
          | [r0, _] =>
            dsimp only
            rw [X86.sepExists_sepConj_left]
            refine X86.sepExists_elim fun bufPtr => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (⌜[r0] = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun ⟨hR0, hBufNe⟩ => ?_
            injection hR0 with hR0'; subst hR0'
            prog_steps
            have hBufEqFalse : ((bufPtr &&& bufPtr) == 0#64) = false := by
              rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hBufNe
            rw [hBufEqFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps
            -- Split 16-byte zero write at target + 0x18 into two 8-byte zeros
            have hSplit16 : X86.ptsTo (target + 0x18#64) .full (AsmCore.leBytes128 0#128) =
                (X86.ptsTo (target + 0x18#64) .full (AsmCore.leBytes64 0#64) ∗
                 X86.ptsTo (target + 0x20#64) .full (AsmCore.leBytes64 0#64)) := by
              have hCat : AsmCore.leBytes128 0#128 =
                  AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64 := rfl
              rw [hCat, X86.ptsTo_append (by decide)]
              simp only [show (AsmCore.leBytes64 0#64).length = 8 from rfl, BitVec.add_assoc,
                show (0x18#64 : BitVec 64) + 8#64 = 0x20#64 from rfl]
            have hSlotLen : (Val.encodeLE .w64 slotVal).length = 8 := by
              cases slotVal with
              | int w _ => cases w <;> simp_all [Val.ty, Val.encodeLE, AsmCore.leBytes64]
              | _ => simp_all [Val.ty]
            have hAbUn : X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
              have h := X86.ptsTo_to_uninit (ab 0) (Val.encodeLE .w64 slotVal)
              rwa [hSlotLen] at h
            refine bupd_bind
              (X86.Entails.trans (by sep_perm : _ ⊢
                (X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal) ∗ _))
                (X86.Entails.trans (X86.sepConj_mono_left _ hAbUn) (X86.bupd_frame_r _ _))) ?_
            refine X86.Entails.trans ?_ (X86.bupd_intro _)
            change _ ⊢ ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗ _)
            rw [X86.sepConj_emp]
            dsimp only [Val.encodeLE]
            rw [hSplit16]
            refine X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
            refine X86.Entails.trans (by
              unfold stdinMutexInitFields X86.ptsToU64 X86.ptsToU32
              sep_perm : _ ⊢
              ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 8) ∗
               (X86.ptsToU64 argPtr .full slotPtr ∗
                X86.ptsToU64 slotPtr .full 0#64 ∗
                (stdinMutexInitFields target bufPtr ∗ Q bufPtr)))) ?_
            exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepExists_intro (fun bp => stdinMutexInitFields target bp ∗ Q bp) bufPtr)))
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact X86.pure_sepConj_elim_left False.elim
      | [] | [_] | _ :: _ :: _ :: _ =>
        exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

/-- `FnSpec` for the `STDOUT` `OnceLock` initialization closure:
    reads `slotPtr := [argPtr]`, `target := [slotPtr] ≠ 0`, zeroes `[slotPtr]`, allocates a
    1024-byte buffer via `__rust_alloc`, and initializes `stdoutLockInitFields target 1024 bufPtr`
    for an existentially returned `bufPtr`. -/
@[expose] def stdoutInitClosureFnSpec (argPtr slotPtr target : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = argPtr ∧ target ≠ 0#64⌝ ∗
          X86.ptsToU64 argPtr .full slotPtr ∗
          X86.ptsToU64 slotPtr .full target ∗
          stdoutLockUninitFields target ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 argPtr .full slotPtr ∗
        X86.ptsToU64 slotPtr .full 0#64 ∗
        (∃ₛ bufPtr : BitVec 64,
          stdoutLockInitFields target 0x400#64 bufPtr ∗ Q bufPtr) }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of the `STDOUT` `OnceLock` init closure. -/
theorem stdoutInitClosure_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (argPtr slotPtr target : BitVec 64) (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (shimStackNeed allocStackNeed : Nat)
    (stackNeed : Nat := max 256 (max (shimStackNeed + 48) (allocStackNeed + 48)))
    (hStackMin : 256 ≤ stackNeed)
    (hShimStack : shimStackNeed + 48 ≤ stackNeed)
    (hAllocStack : allocStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 P Q allocStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtomId)
      ctx (stdoutInitClosureFnSpec argPtr slotPtr target P Q stackNeed tls) := by
  let cert := { rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert_ok
      hStackMin
  let shimRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := fun _ => X86.emp
      post := fun _ rets => match rets with | [_, _] => X86.emp | _ => ⌜False⌝ }
  let allocRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := (rustAllocBytesOkFnSpec 1024 P Q allocStackNeed tls).spec.pre
      post := fun args rets =>
        match rets with
        | [r0, _] => (rustAllocBytesOkFnSpec 1024 P Q allocStackNeed tls).spec.post args [r0]
        | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtomId
        else if s = 1 then pl.symAddr rustNoAllocShimSym
        else if s = 2 then pl.symAddr rustAllocSym
        else if s = 3 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_83AtomId
        else if s = 4 then pl.symAddr optionUnwrapFailedSym
        else pl.symAddr rawVecHandleErrorSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6Ret2 ∧ sp = shimRet2Spec) ∨
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ sp = allocRet2Spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed else if s = 1 then shimStackNeed else if s = 2 then allocStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl hShim
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl hAlloc
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6 hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact ⟨hShimDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hAllocDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hUnwrapDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hErrDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustNoAllocShimSym)
                (addr := envCtx.symAddr 1) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustNoAllocShimSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustNoAllocShimSym false))) := hShimGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustAllocSym)
                (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustAllocSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustAllocSym false))) := hAllocGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := optionUnwrapFailedSym)
                (addr := envCtx.symAddr 4) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym optionUnwrapFailedSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym optionUnwrapFailedSym false))) := hUnwrapGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rawVecHandleErrorSym)
                (addr := envCtx.symAddr 5) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rawVecHandleErrorSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rawVecHandleErrorSym false))) := hErrGot
              rwa [hB] at hG
          calleeStacks := fun c hc => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl <;>
              (simp [env, cert,
                rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert]; omega)
          dataRefAddrs := fun d hd => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert,
              List.mem_singleton] at hd
            subst hd
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [cert, rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcCert,
              List.mem_singleton] at hd
            subst hd; simp at hGot
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [stdoutInitClosureFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, hTargetNe⟩ => ?_
    rcases h0.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : cert.toMidFn.fn.allocas = [{ size := 8, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 argPtr .full slotPtr ∗
             X86.ptsToU64 slotPtr .full target ∗
             stdoutLockUninitFields target ∗ P) ∗
            (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 argPtr .full slotPtr ∗ X86.ptsToU64 slotPtr .full target ∗
        stdoutLockUninitFields target ∗ P ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    unfold stdoutLockUninitFields X86.ptsToU64
    prog_steps
    rename_i slotVal hSlotTy
    have hTgtEqFalse : (target == 0#64) = false := beq_eq_false_iff_ne.mpr hTargetNe
    rw [hTgtEqFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6Ret2) (spec := shimRet2Spec)
      (F := X86.ptsTo argPtr .full (AsmCore.leBytes64 slotPtr) ∗
            X86.ptsTo slotPtr .full (AsmCore.leBytes64 0#64) ∗
            X86.ptsToUninit target 16 ∗ X86.ptsToUninit (target + 0x10#64) 8 ∗
            X86.ptsToUninit (target + 0x18#64) 8 ∗ X86.ptsToUninit (target + 0x20#64) 8 ∗
            X86.ptsToUninit (target + 0x28#64) 8 ∗ X86.ptsToUninit (target + 0x30#64) 1 ∗
            P ∗ X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · change _ ⊢ (X86.emp ∗ _); rw [X86.emp_sepConj]; sep_perm
    · intro retsShim
      change (_ ∗ _) ⊢ _; dsimp only [shimRet2Spec]
      match retsShim with
      | [_, _] =>
        rw [X86.emp_sepConj]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 2) (cc := ccSysv6Ret2) (spec := allocRet2Spec)
          (F := X86.ptsTo argPtr .full (AsmCore.leBytes64 slotPtr) ∗
                X86.ptsTo slotPtr .full (AsmCore.leBytes64 0#64) ∗
                X86.ptsToUninit target 16 ∗ X86.ptsToUninit (target + 0x10#64) 8 ∗
                X86.ptsToUninit (target + 0x18#64) 8 ∗ X86.ptsToUninit (target + 0x20#64) 8 ∗
                X86.ptsToUninit (target + 0x28#64) 8 ∗ X86.ptsToUninit (target + 0x30#64) 1 ∗
                X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [allocRet2Spec, rustAllocBytesOkFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
          exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl)
        · intro retsAlloc
          change (_ ∗ _) ⊢ _; dsimp only [allocRet2Spec, rustAllocBytesOkFnSpec]
          match retsAlloc with
          | [r0, _] =>
            dsimp only
            rw [X86.sepExists_sepConj_left]
            refine X86.sepExists_elim fun bufPtr => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (⌜[r0] = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun ⟨hR0, hBufNe⟩ => ?_
            injection hR0 with hR0'; subst hR0'
            prog_steps
            have hBufEqFalse : ((bufPtr &&& bufPtr) == 0#64) = false := by
              rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hBufNe
            rw [hBufEqFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hMerge10 :
                (X86.ptsToUninit (target + 0x10#64) 8 ∗ X86.ptsToUninit (target + 0x18#64) 8) =
                X86.ptsToUninit (target + 0x10#64) 16 := by
              rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
              simp only [BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl]
            refine X86.Entails.trans (by sep_perm : _ ⊢
              ((X86.ptsToUninit (target + 0x10#64) 8 ∗ X86.ptsToUninit (target + 0x18#64) 8) ∗ _)) ?_
            rw [hMerge10]
            prog_steps
            have hSplit16 : X86.ptsTo target .full (AsmCore.leBytes128 0#128) =
                (X86.ptsTo target .full (AsmCore.leBytes64 0#64) ∗
                 X86.ptsTo (target + 8#64) .full (AsmCore.leBytes32 0#32) ∗
                 X86.ptsTo (target + 0xc#64) .full (AsmCore.leBytes32 0#32)) := by
              have hCat : AsmCore.leBytes128 0#128 =
                  AsmCore.leBytes64 0#64 ++ (AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32) := rfl
              rw [hCat, X86.ptsTo_append (by decide), X86.ptsTo_append (by decide)]
              simp only [show (AsmCore.leBytes64 0#64).length = 8 from rfl,
                show (AsmCore.leBytes32 0#32).length = 4 from rfl, BitVec.add_assoc,
                show (8#64 : BitVec 64) + 4#64 = 0xc#64 from rfl]
            have hSplit10 : X86.ptsTo (target + 0x10#64) .full (AsmCore.leBytes128 (0x400#64 ++ 0#64)) =
                (X86.ptsTo (target + 0x10#64) .full (AsmCore.leBytes64 0#64) ∗
                 X86.ptsTo (target + 0x18#64) .full (AsmCore.leBytes64 0x400#64)) := by
              have hCat : AsmCore.leBytes128 (0x400#64 ++ 0#64) =
                  AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0x400#64 := rfl
              rw [hCat, X86.ptsTo_append (by decide)]
              simp only [show (AsmCore.leBytes64 0#64).length = 8 from rfl, BitVec.add_assoc,
                show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl]
            have hSlotLen : (Val.encodeLE .w64 slotVal).length = 8 := by
              cases slotVal with
              | int w _ => cases w <;> simp_all [Val.ty, Val.encodeLE, AsmCore.leBytes64]
              | _ => simp_all [Val.ty]
            have hAbUn : X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
              have h := X86.ptsTo_to_uninit (ab 0) (Val.encodeLE .w64 slotVal)
              rwa [hSlotLen] at h
            refine bupd_bind
              (X86.Entails.trans (by sep_perm : _ ⊢
                (X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal) ∗ _))
                (X86.Entails.trans (X86.sepConj_mono_left _ hAbUn) (X86.bupd_frame_r _ _))) ?_
            refine X86.Entails.trans ?_ (X86.bupd_intro _)
            change _ ⊢ ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗ _)
            rw [X86.sepConj_emp]
            dsimp only [Val.encodeLE]
            rw [hSplit16, hSplit10]
            refine X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
            refine X86.Entails.trans (by
              unfold stdoutLockInitFields X86.ptsToU64 X86.ptsToU32
              sep_perm : _ ⊢
              ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 8) ∗
               (X86.ptsToU64 argPtr .full slotPtr ∗
                X86.ptsToU64 slotPtr .full 0#64 ∗
                (stdoutLockInitFields target 0x400#64 bufPtr ∗ Q bufPtr)))) ?_
            exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepExists_intro (fun bp => stdoutLockInitFields target 0x400#64 bp ∗ Q bp) bufPtr)))
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact X86.pure_sepConj_elim_left False.elim
      | [] | [_] | _ :: _ :: _ :: _ =>
        exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

/-- `FnSpec` for the `STDOUT` cleanup-init closure (`initializeNCNvB3I_7cleanup0`):
    marks `*flagPtr = 1#8` and initializes `STDOUT` with a zero-capacity dummy `LineWriter`. -/
@[expose] def stdoutCleanupInitClosureFnSpec (argPtr tuplePtr flagPtr target : BitVec 64)
    (flag0 : BitVec 8) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = argPtr ∧ flagPtr ≠ 0#64⌝ ∗
          X86.ptsToU64 argPtr .full tuplePtr ∗
          X86.ptsToU64 tuplePtr .full flagPtr ∗
          X86.ptsToU64 (tuplePtr + 8#64) .full target ∗
          X86.ptsTo flagPtr .full [flag0] ∗
          stdoutLockUninitFields target
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 argPtr .full tuplePtr ∗
        X86.ptsToU64 tuplePtr .full 0#64 ∗
        X86.ptsToU64 (tuplePtr + 8#64) .full target ∗
        X86.ptsTo flagPtr .full [1#8] ∗
        stdoutLockInitFields target 0#64 1#64 }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of the `STDOUT` cleanup-init closure. -/
theorem stdoutCleanupInitClosure_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (argPtr tuplePtr flagPtr target : BitVec 64) (flag0 : BitVec 8)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false)) :
    FnSpecAt runCfg
      (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcAtomId)
      ctx (stdoutCleanupInitClosureFnSpec argPtr tuplePtr flagPtr target flag0 256 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcAtomId
        else if s = 1 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_83AtomId
        else pl.symAddr optionUnwrapFailedSym
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 256 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    exact rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert,
            List.mem_singleton] at hc
          subst hc; exact ⟨hUnwrapDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert,
            List.mem_singleton] at hc
          subst hc
          have hB := gotSlot_bytes_eq (pl := pl) (sym := optionUnwrapFailedSym)
            (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
          have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym optionUnwrapFailedSym false)) .discarded
              (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym optionUnwrapFailedSym false))) := hUnwrapGot
          rwa [hB] at hG
        calleeStacks := fun c hc => by
          simp only [rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert,
            List.mem_singleton] at hc
          subst hc; simp [env,
            rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert]
        dataRefAddrs := fun d hd => by
          simp only [rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert,
            List.mem_singleton] at hd
          subst hd
          exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
        dataRefGotSlots := fun d hd hGot => by
          simp only [rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_7cleanup0E0zE0E0BcCert,
            List.mem_singleton] at hd
          subst hd; simp at hGot
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [stdoutCleanupInitClosureFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, hFlagNe⟩ => ?_
    rcases h0.symm with rfl
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold stdoutLockUninitFields X86.ptsToU64
    -- Merge +0x10 (8) and +0x18 (8) into a 16-byte uninit for `movups [rax+0x10], xmm0`
    have hMerge16 :
        (X86.ptsToUninit (target + 0x10#64) 8 ∗ X86.ptsToUninit (target + 0x18#64) 8) =
        X86.ptsToUninit (target + 0x10#64) 16 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl]
    have hMerge32 :
        (X86.ptsToUninit (target + 0x20#64) 8 ∗ X86.ptsToUninit (target + 0x28#64) 8) =
        X86.ptsToUninit (target + 0x20#64) 16 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, show (0x20#64 : BitVec 64) + 8#64 = 0x28#64 from rfl]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsToUninit (target + 0x10#64) 8 ∗ X86.ptsToUninit (target + 0x18#64) 8) ∗
       (X86.ptsToUninit (target + 0x20#64) 8 ∗ X86.ptsToUninit (target + 0x28#64) 8) ∗ _)) ?_
    rw [hMerge16, hMerge32]
    prog_steps
    have hFlagEqFalse : (flagPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hFlagNe
    rw [hFlagEqFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hSplit0 : X86.ptsTo target .full (AsmCore.leBytes128 0#128) =
        (X86.ptsTo target .full (AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (target + 8#64) .full (AsmCore.leBytes32 0#32) ∗
         X86.ptsTo (target + 0xc#64) .full (AsmCore.leBytes32 0#32)) := by
      have hCat : AsmCore.leBytes128 0#128 =
          AsmCore.leBytes64 0#64 ++ (AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32) := rfl
      rw [hCat, X86.ptsTo_append (by decide), X86.ptsTo_append (by decide)]
      simp only [show (AsmCore.leBytes64 0#64).length = 8 from rfl,
        show (AsmCore.leBytes32 0#32).length = 4 from rfl, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 4#64 = 0xc#64 from rfl]
    have hSplit10 : X86.ptsTo (target + 0x10#64) .full (AsmCore.leBytes128 0#128) =
        (X86.ptsTo (target + 0x10#64) .full (AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (target + 0x18#64) .full (AsmCore.leBytes64 0#64)) := by
      have hCat : AsmCore.leBytes128 0#128 =
          AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64 := rfl
      rw [hCat, X86.ptsTo_append (by decide)]
      simp only [show (AsmCore.leBytes64 0#64).length = 8 from rfl, BitVec.add_assoc,
        show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl]
    have hSplit20 : X86.ptsTo (target + 0x20#64) .full (AsmCore.leBytes128 (0#64 ++ 1#64)) =
        (X86.ptsTo (target + 0x20#64) .full (AsmCore.leBytes64 1#64) ∗
         X86.ptsTo (target + 0x28#64) .full (AsmCore.leBytes64 0#64)) := by
      have hCat : AsmCore.leBytes128 (0#64 ++ 1#64) =
          AsmCore.leBytes64 1#64 ++ AsmCore.leBytes64 0#64 := rfl
      rw [hCat, X86.ptsTo_append (by decide)]
      simp only [show (AsmCore.leBytes64 1#64).length = 8 from rfl, BitVec.add_assoc,
        show (0x20#64 : BitVec 64) + 8#64 = 0x28#64 from rfl]
    unfold stdoutLockInitFields X86.ptsToU64 X86.ptsToU32
    dsimp only [Val.encodeLE]
    rw [hSplit0, hSplit10, hSplit20]
    sep_perm
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Cold-or-Warm `std::io::stdio::stdin` & `std::io::stdio::stdout`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Generic `FnSpec` for a zero-argument `OnceLock::initialize()` transition `P → Q`. -/
@[expose] def onceLockInitZeroArgFnSpec (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ _ => Q }

/-- `FnSpec` for `std::io::stdio::stdin()` handling both cold (`onceVal ≠ 0`) and warm
    (`onceVal = 0`) paths, returning `stdinInstanceAddr pl`. -/
@[expose] def stdinColdOrWarmFnSpec (pl : LinkPlacement) (P Q : X86.SepProp)
    (stackNeed : Nat := 8192) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ rets => ⌜rets = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `std::io::stdio::stdin()` supporting BOTH cold
    (`onceVal ≠ 0`, invoking `OnceLock::initialize`) and warm (`onceVal = 0`) paths. -/
theorem stdin_coldOrWarm_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (onceVal : BitVec 32) (P Q : X86.SepProp) (initStackNeed : Nat)
    (stackNeed : Nat := max 256 (initStackNeed + 48))
    (hStackMin : 256 ≤ stackNeed)
    (hInitStack : initStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWarm : onceVal = 0#32 → (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗ P) ⊢ Q)
    (hCold : onceVal ≠ 0#32 →
      FnSpecAt runCfg
        (pl.atomAddr rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtNtB5_6poison5mutex5MutexINtNtNtNtB7_2io8buffered9bufreader9BufReaderNtNtB1t_5stdio8StdinRawEEE10initializeNCINvB2_11get_or_initNCNvB26_5stdin0E0zEB7AtomId)
        ctx
        (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full onceVal ∗ P) Q
          initStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId) ctx
      (stdinColdOrWarmFnSpec pl
        (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full onceVal ∗ P) Q stackNeed tls) := by
  let cert := { rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert_ok hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId
        else if s = 1 then stdinInstanceAddr pl + 0x30#64
        else if s = 2 then stdinInstanceAddr pl
        else pl.atomAddr rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtNtB5_6poison5mutex5MutexINtNtNtNtB7_2io8buffered9bufreader9BufReaderNtNtB1t_5stdio8StdinRawEEE10initializeNCINvB2_11get_or_initNCNvB26_5stdin0E0zEB7AtomId
      calls := fun s cId sp =>
        s = 3 ∧ cId = ccSysv6 ∧ onceVal ≠ 0#32 ∧
        sp = (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full onceVal ∗ P) Q
          initStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then stackNeed else if s = 3 then initStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) (by rfl)
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hNe, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl,
        show x86CallConvTable.lookup ccSysv6 = some sysv6Cc from rfl] at hLk
      cases hLk; exact hCold hNe
    · exact x86LowerCert_of_check (cert := cert) (cc := sysv6Cc) (by rfl) hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert, List.mem_singleton] at hc
            subst hc; exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert, List.mem_singleton] at hc
            subst hc; simp [env, cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert]; omega
          dataRefAddrs := fun d hd => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env, stdinInstanceAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdinInstanceAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdinInstanceAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩ }
        (by dsimp only [cert]; decide)
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked
    (show x86CallConvTable.lookup ccSysv6 = some sysv6Cc from rfl) fun args => ?_
  dsimp only [stdinColdOrWarmFnSpec]; split
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold X86.ptsToU32
    prog_steps
    by_cases hZero : onceVal = 0#32
    · subst hZero
      simp only [evalCmpPred, L2.cmpPredInvert, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine X86.pure_sepConj_intro_left rfl ?_
      exact hWarm rfl
    · have hNe : (onceVal != 0#32) = true := bne_iff_ne.mpr hZero
      simp only [evalCmpPred, L2.cmpPredInvert, hNe, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 3) (cc := ccSysv6)
        (spec := (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full onceVal ∗ P) Q
          initStackNeed tls).spec)
        (F := X86.emp)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, hZero, rfl⟩ ?_ ?_
      · change _ ⊢ (_ ∗ X86.emp)
        rw [X86.sepConj_emp]; unfold X86.ptsToU32; exact X86.Entails.rfl
      · intro _
        change (_ ∗ X86.emp) ⊢ _
        rw [X86.sepConj_emp]
        prog_steps
        exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

/-- `FnSpec` for `std::io::stdio::stdout()` handling both cold (`onceVal ≠ 0`) and warm
    (`onceVal = 0`) paths, returning `stdoutGlobalAddr pl`. -/
@[expose] def stdoutColdOrWarmFnSpec (pl : LinkPlacement) (P Q : X86.SepProp)
    (stackNeed : Nat := 8192) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ rets => ⌜rets = [.int .w64 (stdoutGlobalAddr pl)]⌝ ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `std::io::stdio::stdout()` supporting BOTH cold
    (`onceVal ≠ 0`, invoking `OnceLock::initialize`) and warm (`onceVal = 0`) paths. -/
theorem stdout_coldOrWarm_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (onceVal : BitVec 32) (P Q : X86.SepProp) (initStackNeed : Nat)
    (stackNeed : Nat := max 256 (initStackNeed + 48))
    (hStackMin : 256 ≤ stackNeed)
    (hInitStack : initStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWarm : onceVal = 0#32 → (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗ P) ⊢ Q)
    (hCold : onceVal ≠ 0#32 →
      FnSpecAt runCfg
        (pl.atomAddr rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_6stdout0E0zEB7AtomId)
        ctx
        (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full onceVal ∗ P) Q
          initStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtomId) ctx
      (stdoutColdOrWarmFnSpec pl
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full onceVal ∗ P) Q stackNeed tls) := by
  let cert := { rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert_ok hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtomId
        else if s = 1 then stdoutGlobalAddr pl + 0x38#64
        else if s = 2 then stdoutGlobalAddr pl
        else pl.atomAddr rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_6stdout0E0zEB7AtomId
      calls := fun s cId sp =>
        s = 3 ∧ cId = ccSysv6 ∧ onceVal ≠ 0#32 ∧
        sp = (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full onceVal ∗ P) Q
          initStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then stackNeed else if s = 3 then initStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) (by rfl)
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hNe, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl,
        show x86CallConvTable.lookup ccSysv6 = some sysv6Cc from rfl] at hLk
      cases hLk; exact hCold hNe
    · exact x86LowerCert_of_check (cert := cert) (cc := sysv6Cc) (by rfl) hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert, List.mem_singleton] at hc
            subst hc; exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert, List.mem_singleton] at hc
            subst hc; simp [env, cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert]; omega
          dataRefAddrs := fun d hd => by
            simp only [cert, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env, stdoutGlobalAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdoutGlobalAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdoutGlobalAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩ }
        (by dsimp only [cert]; decide)
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked
    (show x86CallConvTable.lookup ccSysv6 = some sysv6Cc from rfl) fun args => ?_
  dsimp only [stdoutColdOrWarmFnSpec]; split
  · refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold X86.ptsToU32
    prog_steps
    by_cases hZero : onceVal = 0#32
    · subst hZero
      simp only [evalCmpPred, L2.cmpPredInvert, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine X86.pure_sepConj_intro_left rfl ?_
      exact hWarm rfl
    · have hNe : (onceVal != 0#32) = true := bne_iff_ne.mpr hZero
      simp only [evalCmpPred, L2.cmpPredInvert, hNe, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 3) (cc := ccSysv6)
        (spec := (onceLockInitZeroArgFnSpec
          (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full onceVal ∗ P) Q
          initStackNeed tls).spec)
        (F := X86.emp)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, hZero, rfl⟩ ?_ ?_
      · change _ ⊢ (_ ∗ X86.emp)
        rw [X86.sepConj_emp]; unfold X86.ptsToU32; exact X86.Entails.rfl
      · intro _
        change (_ ∗ X86.emp) ⊢ _
        rw [X86.sepConj_emp]
        prog_steps
        exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
