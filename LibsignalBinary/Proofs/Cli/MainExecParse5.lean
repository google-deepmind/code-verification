/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Parse Helpers, `VecHeapOwn`, & `ParsedCallAt550` (`Cli.MainExecParse5`)

Proves:
1. `cli_try_allocate_in_zero_ok`: zero-capacity contract for `cliTryAllocateInAtom` (`0x248684`),
2. `VecHeapOwn`, `cliAddressOwn_to_words`, `cliAddressOwn_of_words`, and `ParsedCallAt550` at
   `mainAtom + 0x550`,
3. `strVec_head_eq`, `printableAscii_eq_of_bytesOfString_eq`, and `step_main_ccmp_1e8` in
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse5

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  Reaches emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append regsOwn
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right bupd_intro bupd_mono
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.SignalSession (PrintableAsciiArg)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallVal)
open LibsignalBinary.Proofs.Cli.IoDefs (
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliTryAllocateInAtom reaches_pure_4th ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  sliceDescsBytes sliceDescsBytes_length MainStrVecOwn
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Zero-Capacity `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`) -/

/-- Zero-capacity contract for `<RawVecInner>::try_allocate_in(sret: x0, 0, 1, 1)`. -/
@[expose] def cliTryAllocateInZeroSpec (sretPtr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = 1#64 ∧ rb.x3 = 1#64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 1#64

@[simp] theorem cliTryAllocateInZeroSpec_frameX16 (sretPtr : BitVec 64) :
    (cliTryAllocateInZeroSpec sretPtr).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem cliTryAllocateInZeroSpec_frameX30 (sretPtr : BitVec 64) :
    (cliTryAllocateInZeroSpec sretPtr).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cli_try_allocate_in_zero_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr : BitVec 64)
    (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInZeroSpec sretPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliTryAllocateInAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [cliTryAllocateInZeroSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hsret24⟩ => ?_
  subst hx0
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, hx3]
  sym_branch hbr_hi
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 2. `VecHeapOwn`, `CliAddressOwn` Word Decomposition, & `ParsedCallAt550` -/

/-- Heap payload of a `Vec<u8>` / `String` detached from its 24-byte stack header. -/
@[expose] def VecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
     block bufPtr cap)

theorem vecHeapOwn_dealloc (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hcap : cap ≠ 0) :
    VecHeapOwn block cap bufPtr bs ⊢ |==>
      (⌜bufPtr ≠ 0#64 ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold VecHeapOwn
  simp only [hcap, ↓reduceIte]
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  have hjoin : ptsToUninit bufPtr cap =
      (ptsToUninit bufPtr bs.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
    have h := Carbon.ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length)
      (by omega)
    rwa [show bs.length + (cap - bs.length) = cap by omega] at h
  rw [hjoin]
  have hp : bufPtr ≠ 0#64 ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 := ⟨hnz, hc63, hbnd⟩
  refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left hp Entails.rfl))
  sep_frame

theorem rustVecU8Own_to_vecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        VecHeapOwn block cap bufPtr bs := by
  unfold RustVecU8Own VecHeapOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨hp24, hle, hc63, hnz, hbnd⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hp24, hc63⟩ ?_
  simp only [↓reduceIte]
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl))))
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem rustVecU8Own_of_vecHeapOwn (block : BitVec 64 → Nat → SepProp)
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp24 : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecHeapOwn block cap bufPtr bs) ⊢
      RustVecU8Own block ptr .full bs := by
  unfold RustVecU8Own VecHeapOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  have hperm :
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          if cap = 0 then emp
          else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap)) ⊢
      (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap) := by sep_perm
  refine Entails.trans hperm ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  exact pure_sepConj_intro_left ⟨hp24, hle, hc63, hnz, hbnd⟩ Entails.rfl

private theorem leBytes64_head_tail (w : BitVec 64) :
    leBytes64 w =
      w.truncate 8 :: [w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8,
        w.extractLsb' 32 8, w.extractLsb' 40 8, w.extractLsb' 48 8, w.extractLsb' 56 8] := by
  simp only [leBytes64, List.cons.injEq, and_true]
  ext i hi
  simp

theorem cliAddressOwn_to_words (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr .full name devId ⊢
      ∃ₛ (cap : Nat) (bufPtr devWord : BitVec 64),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ devWord.truncate 8 = devId⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsToU64 (ptr + 24#64) .full devWord ∗
        VecHeapOwn block cap bufPtr name := by
  unfold CliAddressOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨hp32, hlen7⟩
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_to_vecHeapOwn block ptr name)) ?_
  rw [Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨_, hc63⟩
  let devWord : BitVec 64 := word64OfBytesLE (devId :: pad7) 0
  have hle : leBytes64 devWord = devId :: pad7 := by
    have h := Carbon.Pure.leBytes64_word64OfBytesLE (xs := devId :: pad7) (off := 0)
      (by simp [hlen7])
    simpa [List.take_of_length_le (by simp [hlen7] : (devId :: pad7).length ≤ 8)] using h
  have htr : devWord.truncate 8 = devId :=
    (List.cons.inj ((leBytes64_head_tail devWord).symm.trans hle)).1
  have hjoin :
      (ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) =
      ptsToU64 (ptr + 24#64) .full devWord := by
    dsimp only [ptsToU8, ptsToU64]
    rw [hle]
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [devId])
      (bs2 := pad7) (by simp [hlen7])
    have ha : (ptr + 24#64) + BitVec.ofNat 64 [devId].length = ptr + 25#64 := by
      change (ptr + 24#64) + 1#64 = ptr + 25#64; bv_omega
    rw [ha] at h1; exact h1.symm
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ devWord)
  refine pure_sepConj_intro_left ⟨hp32, hc63, htr⟩ ?_
  rw [hjoin]
  sep_perm

theorem cliAddressOwn_of_words (block : BitVec 64 → Nat → SepProp)
    {ptr bufPtr devWord : BitVec 64} {cap : Nat} {name : List (BitVec 8)} {devId : BitVec 8}
    (hp32 : ptr.toNat + 32 ≤ 2 ^ 64) (htr : devWord.truncate 8 = devId) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU64 (ptr + 24#64) .full devWord ∗
      VecHeapOwn block cap bufPtr name) ⊢
      CliAddressOwn block ptr .full name devId := by
  unfold CliAddressOwn
  let pad7 : List (BitVec 8) :=
    [devWord.extractLsb' 8 8, devWord.extractLsb' 16 8, devWord.extractLsb' 24 8,
      devWord.extractLsb' 32 8, devWord.extractLsb' 40 8, devWord.extractLsb' 48 8,
      devWord.extractLsb' 56 8]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hp32, rfl⟩ ?_
  have hsplit :
      ptsToU64 (ptr + 24#64) .full devWord =
      (ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) := by
    dsimp only [ptsToU64, ptsToU8]
    rw [leBytes64_head_tail devWord, htr]
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := .full) (bs1 := [devId])
      (bs2 := pad7) (by simp [pad7])
    have ha : (ptr + 24#64) + BitVec.ofNat 64 [devId].length = ptr + 25#64 := by
      change (ptr + 24#64) + 1#64 = ptr + 25#64; bv_omega
    rwa [ha] at h1
  rw [hsplit]
  refine Entails.trans (Q :=
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        VecHeapOwn block cap bufPtr name) ∗
      ptsToU8 (ptr + 24#64) .full devId ∗ ptsTo (ptr + 25#64) .full pad7) (by sep_perm) ?_
  exact sepConj_mono_left _ (rustVecU8Own_of_vecHeapOwn block (by omega))

/-- Register, stack-slot (`+0x40`, `+0x48`, `+0x58`), and heap ownership state at `mainAtom + 0x550`
after parsing a valid `init` / `send` / `recv` command. -/
@[expose] def ParsedCallAt550 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs) (call : CliCallVal) : SepProp :=
  match call with
  | .init peerName peerDev bundleBs =>
    ∃ₛ (nameCap bundleCap : Nat) (namePtr bundlePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ bundleCap < 2 ^ 63 ∧
        (bundleCap = 0 ↔ bundleBs.length = 0) ∧ (bundleCap ≠ 0 → bundleCap = bundleBs.length) ∧
        rb.x21 = bundlePtr ∧ rb.x22 = BitVec.ofNat 64 peerName.length ∧
        rb.x25 = BitVec.ofNat 64 nameCap ∧ rb.x26 = BitVec.ofNat 64 bundleBs.length ∧
        rb.x28 = (bundlePtr &&& 0xffffffff00000000#64)⌝ ∗
      ptsToU64 (spF + 0x40#64) .full devWord ∗
      ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bundleCap) ∗
      ptsToU64 (spF + 0x58#64) .full namePtr ∗
      VecHeapOwn block nameCap namePtr peerName ∗
      VecHeapOwn block bundleCap bundlePtr bundleBs
  | .send peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧
        rb.x22 = namePtr ∧ rb.x25 = 0x8000000000000002#64 ∧ rb.x28 = 0#64⌝ ∗
      ptsToU64 (spF + 0x40#64) .full (BitVec.ofNat 64 peerName.length) ∗
      ptsToU64 (spF + 0x48#64) .full devWord ∗
      ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 nameCap) ∗
      VecHeapOwn block nameCap namePtr peerName
  | .recv peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
      ⌜devWord.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧
        rb.x22 = namePtr ∧ rb.x25 = 0x8000000000000003#64 ∧ rb.x28 = 0#64⌝ ∗
      ptsToU64 (spF + 0x40#64) .full (BitVec.ofNat 64 peerName.length) ∗
      ptsToU64 (spF + 0x48#64) .full devWord ∗
      ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 nameCap) ∗
      VecHeapOwn block nameCap namePtr peerName
  | .keygen _ _ _ => ⌜False⌝

/-! ## 3. `MainStrVecOwn` Head Accessors, ASCII Injectivity, & `ccmp` Helper -/

theorem strVec_head_eq (block : BitVec 64 → Nat → SepProp)
    {strCap : Nat} {strBufPtr p0 : BitVec 64} {bs0 : List (BitVec 8)}
    {tl : List (BitVec 64 × List (BitVec 8))} (htl : tl.length ≤ 2048) :
    MainStrVecOwn block strCap strBufPtr ((p0, bs0) :: tl) =
      (⌜4 ≤ strCap ∧ ((p0, bs0) :: tl).length ≤ strCap ∧ strCap ≤ 4096 ∧
          strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧
          strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 strBufPtr .full p0 ∗
        ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes tl) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * ((p0, bs0) :: tl).length))
          (16 * (strCap - ((p0, bs0) :: tl).length)) ∗
        block strBufPtr (16 * strCap)) := by
  unfold MainStrVecOwn
  have hcons : sliceDescsBytes ((p0, bs0) :: tl) =
      leBytes64 p0 ++ (leBytes64 (BitVec.ofNat 64 bs0.length) ++ sliceDescsBytes tl) := rfl
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [hcons]
  have hpair := (ptsToU64_pair_eq strBufPtr p0 (BitVec.ofNat 64 bs0.length)).symm
  have happ :
      ptsTo strBufPtr .full
        (leBytes64 p0 ++ (leBytes64 (BitVec.ofNat 64 bs0.length) ++ sliceDescsBytes tl)) =
      (ptsTo strBufPtr .full (leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length)) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes tl)) := by
    rw [← List.append_assoc]
    have hlen16 : (leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length)).length = 16 := rfl
    have h := ptsTo_append (addr := strBufPtr) (dq := .full)
      (bs1 := leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 bs0.length))
      (bs2 := sliceDescsBytes tl)
      (by rw [hlen16, sliceDescsBytes_length]; omega)
    rwa [hlen16] at h
  rw [happ, hpair]
  simp only [Carbon.sepConj_assoc]

private theorem ascii_list_inj : ∀ (l1 l2 : List Char),
    (∀ c ∈ l1, c.toNat < 256) → (∀ c ∈ l2, c.toNat < 256) →
    l1.map (fun c => BitVec.ofNat 8 c.toNat) = l2.map (fun c => BitVec.ofNat 8 c.toNat) →
    l1 = l2
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | c1 :: r1, c2 :: r2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hc : c1 = c2 := by
      apply Char.ext
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h.1
      have lt1 := h1 c1 List.mem_cons_self
      have lt2 := h2 c2 List.mem_cons_self
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2] at ht
      exact ht
    rw [hc, ascii_list_inj r1 r2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h.2]

theorem printableAscii_eq_of_bytesOfString_eq {s lit : String}
    (hs : PrintableAsciiArg s) (hlit : ∀ c ∈ lit.toList, c.toNat < 256)
    (heq : bytesOfString s = bytesOfString lit) : s = lit :=
  String.ext (ascii_list_inj s.toList lit.toList
    (fun c hc => Nat.lt_trans (hs.2 c hc).2 (by decide)) hlit heq)

theorem four_bytes_eq_of_word32 {bs : List (BitVec 8)} {w : BitVec 32}
    (hlen : bs.length = 4) (hw : word32OfBytesLE bs 0 = w) :
    bs = leBytes32 w := by
  have h := Carbon.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [hw] at h
  simpa [List.take_of_length_le (by omega : bs.length ≤ 4)] using h.symm

theorem six_bytes_eq_of_words {b0 b1 b2 b3 b4 b5 : BitVec 8}
    {w4 : BitVec 32} {w2 : BitVec 16}
    (hw4 : word32OfBytesLE [b0, b1, b2, b3] 0 = w4)
    (hw2 : word16OfBytesLE [b4, b5] 0 = w2) :
    [b0, b1, b2, b3, b4, b5] = leBytes32 w4 ++ leBytes16 w2 := by
  have h1 := Carbon.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  have h2 := Carbon.Pure.leBytes16_word16OfBytesLE (xs := [b4, b5]) (off := 0) (by simp)
  rw [hw4] at h1; rw [hw2] at h2
  have e1 : [b0, b1, b2, b3] = leBytes32 w4 := by simpa using h1.symm
  have e2 : [b4, b5] = leBytes16 w2 := by simpa using h2.symm
  change [b0, b1, b2, b3] ++ [b4, b5] = _
  rw [e1, e2]

/-- Steps `0x1e8: 7a490100 ccmp w8, w9, #0x0, eq` inside `mainAtom`. -/
theorem step_main_ccmp_1e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hcont : Reaches onExit (pl.atomAddr mainAtom.id + 0x1ec#64)
      (ctx ∗ regsOwn { rb with pstate :=
        (Carbon.evalCondComparePure (pl.atomAddr mainAtom.id + 0x1e8#64)
          .W32 true false (.gpr 8#5) 0#64 (.gpr 9#5) 0#4 .EQ rb).2.pstate } ∗ R) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x1e8#64) (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr mainAtom.id + 0x1e8#64
  have hw := Entails.trans hcode
    (Carbon.ObjLink.codeAtomLoaded_word_noReloc (off := 0x1e8)
      (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide))
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (Carbon.sepConj_elim_left ctx _)
      (Entails.trans hw (Carbon.sepConj_elim_left _ _))
  have hcode_at : ctx ⊢ Carbon.codeAt pc (Arm64.leBytes32 0x7a490100#32) := by
    have h := Entails.trans hw (Carbon.sepConj_elim_right _ _)
    rwa [show Arm64.word32OfBytesLE mainAtom.bytes 0x1e8 = 0x7a490100#32 by atom_decide] at h
  refine Reaches.assert_pure hpure fun halign => ?_
  have hrb_eq :
      (Carbon.evalCondComparePure pc .W32 true false (.gpr 8#5) 0#64 (.gpr 9#5) 0#4 .EQ rb).2 =
      { rb with pstate :=
        (Carbon.evalCondComparePure pc .W32 true false (.gpr 8#5) 0#64 (.gpr 9#5) 0#4 .EQ rb).2.pstate } := by
    dsimp only [Carbon.evalCondComparePure, Carbon.evalAddSubNoCarry,
      Carbon.applyOptPState, MachineRegs.setPState]
    split <;> cases rb <;> rfl
  have hdec : Arm64.decode 0x7a490100#32 =
      some (.condCompareReg .W32 true (.gpr 8#5) (.gpr 9#5) 0#4 .EQ) := by decide
  have hpc_eq :
      (Carbon.evalCondComparePure (pl.atomAddr mainAtom.id + 0x1e8#64)
        .W32 true false (.gpr 8#5) 0#64 (.gpr 9#5) 0#4 .EQ rb).1 =
      pl.atomAddr mainAtom.id + 0x1ec#64 := by
    dsimp only [Carbon.evalCondComparePure]; split <;> (rw [BitVec.add_assoc]; rfl)
  refine Reaches.step_pure_in_ctx hcode_at halign hdec
    (by dsimp only [Carbon.evalPureInstr?]) ?_
  dsimp only [pc] at hrb_eq
  rw [hpc_eq, hrb_eq]
  exact hcont

end LibsignalBinary.Proofs.Cli.MainExecParse5
