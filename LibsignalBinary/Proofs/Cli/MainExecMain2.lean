/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.IoBase
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.Io

/-!
# `libsignal-cli` Unified `read_file("coins")` Specification (`Cli.MainExecMain2`)

Combines `read_file_missing_sym_ok` (via `m.heap_eq_errno_sep` for `ErrnoOwn`) and
`read_file_existing_sym_ok` over `v0.92.0` `FsTree` into `readFileCoinsSpec` and
`read_file_coins_sym_ok` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain2

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AsmCore (S_IRUSR)
open AtomSep (
  SepProp SepPersistent Entails AbiSpec AbiCallOk Reaches Dfrac ValidRelFilePath cStringOfBytes
  fsResolveTargetIno? fsTreePathHasMode
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow fsTreeOwn
  pure_sepConj_intro_left sepConj_mono sepConj_mono_right sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Cli.Io (read_file_missing_sym_ok read_file_existing_sym_ok)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes)

/-- Filesystem tree precondition ensuring `read_file("coins")` resolves cleanly either as `ENOENT`
(`rawCoins? = none`) or as a readable regular file (`rawCoins? = some content`). -/
@[expose] def CoinsTreeValid (tree : FsTree) (rawCoins? : Option (List (BitVec 8))) : Prop :=
  let norm := normalizePath (cStringOfBytes coinsPathBytes)
  tree.entries norm = rawCoins?.map FsEntry.file ∧
  match rawCoins? with
  | none =>
    fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
      (cStringOfBytes coinsPathBytes) (followLast := true)) = some none
  | some _ =>
    fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
      (cStringOfBytes coinsPathBytes) (followLast := true)) = some (tree.lookupName norm) ∧
    fsTreePathHasMode tree norm S_IRUSR = true

/-- Postcondition slice of `read_file("coins")` written into `sretPtr` (`24` B) plus `m.Heap`. -/
abbrev CoinsSretPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (rawCoins? : Option (List (BitVec 8))) (pa1 sa1 : Nat) : SepProp :=
  if (rawCoins?.getD []).length ≤ FILE_CAP then
    ∃ₛ (cap : Nat) (ptr : BitVec 64) (pa2 sa2 : Nat),
      ⌜cap ≤ FILE_CAP ∧ pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 8#64) .full ptr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
      RustVecU8Buf m.Block cap ptr (rawCoins?.getD []) ∗
      m.Heap pa2 sa2
  else
    ∃ₛ (pa2 sa2 : Nat),
      ⌜pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2⌝ ∗
      ptsToU64 sretPtr .full (-1#64) ∗
      ptsToUninit (sretPtr + 8#64) 16 ∗
      m.Heap pa2 sa2

/-- Unified `AbiSpec` for `libsignal_cli_io::read_file("coins")` covering missing (`ENOENT` →
`Ok(Vec::new())`), in-cap existing (`Ok(vec)`), and over-cap existing (`Err` `-1#64`). -/
@[expose] def readFileCoinsSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac)
    (tree : FsTree) (rawCoins? : Option (List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = 5#64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      pathPtr.toNat + 5 ≤ 2 ^ 64 ∧
      CoinsTreeValid tree rawCoins? ∧
      IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    ptsTo pathPtr .discarded coinsPathBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    ptsTo pathPtr .discarded coinsPathBytes ∗
    CoinsSretPost m sretPtr rawCoins? physAvail slotsAvail

#derive_abi_frames readFileCoinsSpec

/-- `pl.symAddr readFileSym` satisfies `readFileCoinsSpec` on `v0.92.0` `FsTree`. -/
theorem read_file_coins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileCoinsSpec m sretPtr pathPtr dqFs tree rawCoins? physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [readFileCoinsSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = 5#64 ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pathPtr.toNat + 5 ≤ 2 ^ 64 ∧
        CoinsTreeValid tree rawCoins? ∧
        IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        ptsToUninit sretPtr 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
        m.Heap physAvail slotsAvail))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1, hsnz, hsal, hs24, hpb, hvalid, hp, hs⟩ => ?_)
  have hrel : ValidRelFilePath (cStringOfBytes coinsPathBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases rawCoins? with
  | none =>
    obtain ⟨hent, hres⟩ := hvalid
    have hmiss := (read_file_missing_sym_ok (onExit := onExit) sretPtr pathPtr dqFs .discarded tree coinsPathBytes
      hpl hctx).frame (m.HeapCore physAvail slotsAvail) rb
      (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) hsp (Nat.le_add_right _ _)
    dsimp only [AbiSpec.frame, Io.readFileMissingSpec, IoDefs.readFileMissingSpec] at hmiss
    have hpure : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 coinsPathBytes.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ coinsPathBytes.length < 4096 ∧
        0#8 ∉ coinsPathBytes ∧ pathPtr.toNat + coinsPathBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes coinsPathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes coinsPathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
          (cStringOfBytes coinsPathBytes) (followLast := true)) = some none :=
      ⟨hx8, hx0, hx1, hsnz, hsal, hs24, by decide, by decide, hpb, hrel, hent, hres⟩
    rw [eq_true hpure] at hmiss; simp only [AtomSep.pure_true, AtomSep.emp_sepConj] at hmiss
    refine Reaches.mono_pre (by rw [m.heap_eq_errno_sep physAvail slotsAvail]; sep_perm)
      (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hmiss)
    dsimp only [CoinsSretPost]
    simp only [Option.getD_none, List.length_nil, Nat.zero_le, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
      (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
        (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore physAvail slotsAvail))) ?_
    rw [← m.heap_eq_errno_sep physAvail slotsAvail]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    refine Entails.trans ?_ (sepExists_intro _ physAvail); refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨Nat.zero_le _, Nat.sub_le _ _, Nat.sub_le _ _⟩ ?_
    unfold RustVecU8Buf; simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left (by decide) Entails.rfl))))
  | some content =>
    obtain ⟨hent, hres, hmode⟩ := hvalid
    have hex := read_file_existing_sym_ok (onExit := onExit) m sretPtr pathPtr dqFs .discarded
      tree coinsPathBytes content physAvail slotsAvail hpl hctx hm rb
      (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) hsp (Nat.le_refl _)
    dsimp only [Io.readFileExistingSpec, IoDefs.readFileExistingSpec] at hex
    have hpure : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 coinsPathBytes.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        coinsPathBytes.length < 4096 ∧ 0#8 ∉ coinsPathBytes ∧ pathPtr.toNat + coinsPathBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes coinsPathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file content) ∧
        fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
          (cStringOfBytes coinsPathBytes) (followLast := true)) =
          some (tree.lookupName (normalizePath (cStringOfBytes coinsPathBytes))) ∧
        fsTreePathHasMode tree (normalizePath (cStringOfBytes coinsPathBytes)) S_IRUSR = true ∧
        IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail :=
      ⟨hx8, hx0, hx1, hsnz, hsal, hs24, by decide, by decide, hpb, hrel, hent, hres, hmode, hp, hs⟩
    rw [eq_true hpure] at hex; simp only [AtomSep.pure_true, AtomSep.emp_sepConj] at hex
    exact Reaches.mono_pre (by sep_perm) hex

end LibsignalBinary.Proofs.Cli.MainExecMain2
