/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops
meta import Lean
meta import GeneratedLean.CryptoAtoms

/-!
# AAPCS64 Spec, Sub-Atom Slices, Prologue, & Epilogue for `validate_pk_bytes` (`ValidatePkSteps`)

Defines `ValidatePkPlacement`, `ValidatePkLoadedCtx`, `validatePkBytesSpec`, sub-atom glue slices,
epilogue (`+0x081c .. +0x0848`), and prologue + `SHA3-256` hash check (`+0x0000 .. +0x00d8`) for
`mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes64_length leBytes128_length leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon (Dfrac SepProp SepPersistent Entails MachineRegs AbiSpec AbiCallOk
  CalleeSavedPreserved Reaches StackBelow regsOwn emp ptsTo ptsTo_append ptsTo_uninit_of_full
  ptsToUninit ptsToUninit_add sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_sepConj bupd_frame_l bupd_frame_r pers_dup readSlice_zero_full
  stackBelow_alloc stackBelow_free_uninit step_atom_tail_jump26)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded step_atom_pure_noReloc)
open VerifiedLibraries.MuslRust (memcpyAtom memsetAtom memcpyUninitSpec memsetUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec_frameX16
  memsetUninitSpec_frameX30 memcpy_uninit_sym_ok memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom cst16_off3bc0Atom)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec bcmpSpec_frameX16 bcmpSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (memcmp_atom_ok)
open CryptoGames.MLKEM (mlkem768Incremental)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256 sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom KeccakNeonPlacement KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_06SingleSpec keccak2_136_06SingleSpec_frameX16 keccak2_136_06SingleSpec_frameX30 KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_validate_pk_bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (subAtom shiftPl dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (evalPure_mvni4s_msl16_3 evalPure_dup8h)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (cst3bc0Vec ofNat64_eq_64_iff
  ofNat64_eq_1152_iff validPkBytes_false_of_hdr_ne validPkBytes_false_of_ek_ne
  eq32_iff_four_word64 validPkBytes_false_of_hash_ne)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops (enter_subslice_keep_ctx exit_subslice)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  bcmpSpec_frameX16 bcmpSpec_frameX30 keccak2_136_06SingleSpec_frameX16 keccak2_136_06SingleSpec_frameX30

/-! ## 1. Symbol, Placement, Loaded Context, & AAPCS64 Specification -/

/-- Mangled symbol name for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`. -/
abbrev validatePkBytesSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytes"

/-- CodeAtom alias for `mlkem768::incremental::validate_pk_bytes`. -/
abbrev validatePkAtom : Carbon.ObjLink.CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom

/-- Static symbol-resolution and veneer-absence invariants for `validate_pk_bytes` and its callees. -/
structure ValidatePkPlacement (pl : LinkPlacement) : Prop extends KeccakNeonPlacement pl where
  sym_validate_pk_bytes : pl.symAddr validatePkBytesSym = pl.atomAddr validatePkAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_bcmp : pl.symAddr "bcmp" = pl.atomAddr bcmpAtom.id := by decide
  sym_memcmp : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id := by decide
  ven_bcmp : pl.veneerAt bcmpAtom.id 0 = none := by decide
  ven_048 : pl.veneerAt validatePkAtom.id 0x048 = none := by decide
  ven_088 : pl.veneerAt validatePkAtom.id 0x088 = none := by decide
  ven_24c : pl.veneerAt validatePkAtom.id 0x24c = none := by decide
  ven_360 : pl.veneerAt validatePkAtom.id 0x360 = none := by decide
  ven_434 : pl.veneerAt validatePkAtom.id 0x434 = none := by decide
  ven_448 : pl.veneerAt validatePkAtom.id 0x448 = none := by decide
  ven_578 : pl.veneerAt validatePkAtom.id 0x578 = none := by decide
  ven_588 : pl.veneerAt validatePkAtom.id 0x588 = none := by decide
  ven_6b4 : pl.veneerAt validatePkAtom.id 0x6b4 = none := by decide
  ven_6c4 : pl.veneerAt validatePkAtom.id 0x6c4 = none := by decide
  ven_7e8 : pl.veneerAt validatePkAtom.id 0x7e8 = none := by decide
  ven_7fc : pl.veneerAt validatePkAtom.id 0x7fc = none := by decide
  ven_818 : pl.veneerAt validatePkAtom.id 0x818 = none := by decide

/-- Persistent code and `.rodata` context for `validate_pk_bytes` and its callees. -/
@[expose] def ValidatePkLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded validatePkAtom pl ∗ KeccakNeonLoadedCtx pl ∗ CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded bcmpAtom pl ∗ CodeAtomLoaded memcmpAtom pl ∗ RODataAtomLoaded cst16_off3bc0Atom pl

instance instSepPersistentValidatePkLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ValidatePkLoadedCtx pl) := by unfold ValidatePkLoadedCtx; infer_instance

/-- AAPCS64 contract for `mlkem768::incremental::validate_pk_bytes(hdr @ x0/x1, ek @ x2/x3)`.
Frame uses `64 + 4096 + 624 = 4784` B plus `1040` B for `keccak2<136, 0x06>` (`stackNeed := 5824`). -/
@[expose] def validatePkBytesSpec (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : AbiSpec where
  stackNeed := 5824
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = ekPtr ∧ rb.x3 = BitVec.ofNat 64 ek.length ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek
  post := fun _ rb' =>
    ⌜(if mlkem768Incremental.validPkBytes hdr ek then rb'.x0 = 0xff#64
      else (rb'.x0 = 0#64 ∨ rb'.x0 = 2#64)) ∧
      (rb'.x0.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek⌝ ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

@[simp] theorem validatePkBytesSpec_frameX16 (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem validatePkBytesSpec_frameX30 (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Sub-Atom Slices, Callee Lifts, & Epilogue (`+0x081c .. +0x0848`) -/

open Lean Meta in
local elab "vpk_slice%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat; let len := lenStx.getNat
  let nm ← resolveGlobalConstNoOverload atomId
  let mut cur ← whnf (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) (mkConst nm))
  for _ in [0 : start] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    cur := cur.getArg! 2
  let mut elems : Array Expr := Array.mkEmpty len
  for _ in [0 : len] do
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    elems := elems.push (cur.getArg! 1); cur := cur.getArg! 2
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let consFn := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut res := mkApp (mkConst ``List.nil [0]) bv8Ty
  for idx in [0 : elems.size] do res := mkApp2 consFn elems[elems.size - 1 - idx]! res
  return res

@[expose] def segGlue238 : Carbon.ObjLink.CodeAtom := subAtom 20 (vpk_slice% validatePkAtom 0x0238 0x0014)
@[expose] def segGlue250 : Carbon.ObjLink.CodeAtom := subAtom 21 (vpk_slice% validatePkAtom 0x0250 0x0020)
@[expose] def segGlue350 : Carbon.ObjLink.CodeAtom := subAtom 22 (vpk_slice% validatePkAtom 0x0350 0x0010)
@[expose] def segGlue364 : Carbon.ObjLink.CodeAtom := subAtom 23 (vpk_slice% validatePkAtom 0x0364 0x0020)
@[expose] def segGlue424 : Carbon.ObjLink.CodeAtom := subAtom 24 (vpk_slice% validatePkAtom 0x0424 0x0010)
@[expose] def segGlue438 : Carbon.ObjLink.CodeAtom := subAtom 25 (vpk_slice% validatePkAtom 0x0438 0x0010)
@[expose] def segGlue44c : Carbon.ObjLink.CodeAtom := subAtom 26 (vpk_slice% validatePkAtom 0x044c 0x001c)
@[expose] def segGlue560 : Carbon.ObjLink.CodeAtom := subAtom 27 (vpk_slice% validatePkAtom 0x0560 0x0018)
@[expose] def segGlue57c : Carbon.ObjLink.CodeAtom := subAtom 28 (vpk_slice% validatePkAtom 0x057c 0x000c)
@[expose] def segGlue58c : Carbon.ObjLink.CodeAtom := subAtom 29 (vpk_slice% validatePkAtom 0x058c 0x0018)
@[expose] def segGlue6b8 : Carbon.ObjLink.CodeAtom := subAtom 30 (vpk_slice% validatePkAtom 0x06b8 0x000c)
@[expose] def segGlue6c8 : Carbon.ObjLink.CodeAtom := subAtom 31 (vpk_slice% validatePkAtom 0x06c8 0x0018)
@[expose] def segGlue7d8 : Carbon.ObjLink.CodeAtom := subAtom 32 (vpk_slice% validatePkAtom 0x07d8 0x0010)
@[expose] def segGlue7ec : Carbon.ObjLink.CodeAtom := subAtom 33 (vpk_slice% validatePkAtom 0x07ec 0x0010)
@[expose] def segGlue800 : Carbon.ObjLink.CodeAtom := subAtom 34 (vpk_slice% validatePkAtom 0x0800 0x0018)
private def segTail81c   : Carbon.ObjLink.CodeAtom := subAtom 35 (vpk_slice% validatePkAtom 0x081c 0x002c)
private def segMov2      : Carbon.ObjLink.CodeAtom := subAtom 36 (vpk_slice% validatePkAtom 0x0820 0x0004)
private def segEpi824    : Carbon.ObjLink.CodeAtom := subAtom 37 (vpk_slice% validatePkAtom 0x0824 0x001c)

abbrev VpkRetPost (rb0 : MachineRegs) (hdrPtr ekPtr : BitVec 64)
    (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp 5824 ∗ (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek).post rb0 rb'

theorem vpk_code {pl : LinkPlacement} :
    ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded validatePkAtom pl := by unfold ValidatePkLoadedCtx; sep_cancel

theorem exit_subslice_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {idx start len : Nat} {bs : List (BitVec 8)}
    {rb' : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 (start + len))
      (ValidatePkLoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr validatePkAtom.id + BitVec.ofNat 64 start)) ∗
        regsOwn rb' ∗ (ValidatePkLoadedCtx pl ∗ R)) post :=
  exit_subslice (idx := idx) (start := start) (len := len) (Reaches.mono_pre (by sep_perm) hcont)

theorem vpk_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (ValidatePkLoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx KeccakNeonLoadedCtx; sep_cancel)
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem vpk_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) :
    AbiCallOk onExit (pl.symAddr "memset") (ValidatePkLoadedCtx pl) memsetUninitSpec :=
  AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx; sep_cancel) (memset_uninit_sym_ok hpl.sym_memset)

private theorem vpk_keccak_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (ValidatePkLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx; sep_cancel) (hk.keccak2_136_06_single_ok onExit dqDesc dq p msg)

theorem vpk_bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") (ValidatePkLoadedCtx pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; apply AbiCallOk.of_exact_stack; intro rb hsp
  have hbcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded bcmpAtom pl := by unfold ValidatePkLoadedCtx; sep_cancel
  have hmemcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memcmpAtom pl := by unfold ValidatePkLoadedCtx; sep_cancel
  have htgt : pl.callTarget bcmpAtom.id 0 (.sym "memcmp" false) = pl.atomAddr memcmpAtom.id := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_bcmp]; exact hpl.sym_memcmp
  rw [show pl.atomAddr bcmpAtom.id = pl.atomAddr bcmpAtom.id + BitVec.ofNat 64 0 by simp]
  refine step_atom_tail_jump26 hbcmp rfl rfl rfl rfl (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]; exact memcmp_atom_ok hmemcmp p1 p2 dq1 dq2 bs1 bs2

private theorem drop_pers {A B : SepProp} [SepPersistent A] : A ∗ B ⊢ B := by sep_cancel

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post := h r rfl

private theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

theorem sp_off_va {sp : BitVec 64} (off len : Nat)
    (hsp : sp.toNat + 4784 ≤ 2 ^ 64) (hle : off + len ≤ 4784 := by decide) (_hpos : 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem sp_uninit_merge (sp : BitVec 64) (off m n off2 mn : Nat)
    (hoff : off + m = off2 := by rfl) (hmn : m + n = mn := by rfl) (h64 : mn ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗ ptsToUninit (sp + BitVec.ofNat 64 off2) n) =
      ptsToUninit (sp + BitVec.ofNat 64 off) mn := by
  subst hoff hmn; rw [ptsToUninit_add h64, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  hn ▸ ptsTo_uninit_of_full p bs

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

theorem leBytes128_pair_0 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [leBytes128_word128OfBytesLE (by simp [ha, hb]), List.drop_zero, List.take_left' ha]

theorem leBytes128_pair_16 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [leBytes128_word128OfBytesLE (by simp [ha, hb]), List.drop_left' ha, List.take_of_length_le (by simp [hb])]

@[expose] def VpkFixedSaved (rb0 rb : MachineRegs) : Prop :=
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧ rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧ rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧ rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧ rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem vpkFixedSaved_refl (rb0 : MachineRegs) : VpkFixedSaved rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vpkFixedSaved_step {rb0 a b : MachineRegs}
    (h0 : VpkFixedSaved rb0 a) (hcs : CalleeSavedPreserved a b) : VpkFixedSaved rb0 b :=
  ⟨hcs.x24_eq.trans h0.1, hcs.x25_eq.trans h0.2.1, hcs.x26_eq.trans h0.2.2.1,
   hcs.x27_eq.trans h0.2.2.2.1, hcs.d8_eq.trans h0.2.2.2.2.1, hcs.d9_eq.trans h0.2.2.2.2.2.1,
   hcs.d10_eq.trans h0.2.2.2.2.2.2.1, hcs.d11_eq.trans h0.2.2.2.2.2.2.2.1,
   hcs.d12_eq.trans h0.2.2.2.2.2.2.2.2.1, hcs.d13_eq.trans h0.2.2.2.2.2.2.2.2.2.1,
   hcs.d14_eq.trans h0.2.2.2.2.2.2.2.2.2.2.1, hcs.d15_eq.trans h0.2.2.2.2.2.2.2.2.2.2.2⟩

theorem vpkFixedSaved_call {rb0 a a' b : MachineRegs}
    (h0 : VpkFixedSaved rb0 a') (hcs : CalleeSavedPreserved a b)
    (hx : a.x24 = a'.x24 ∧ a.x25 = a'.x25 ∧ a.x26 = a'.x26 ∧ a.x27 = a'.x27 := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (hd : a.simd.v8 = a'.simd.v8 ∧ a.simd.v9 = a'.simd.v9 ∧ a.simd.v10 = a'.simd.v10 ∧
      a.simd.v11 = a'.simd.v11 ∧ a.simd.v12 = a'.simd.v12 ∧ a.simd.v13 = a'.simd.v13 ∧
      a.simd.v14 = a'.simd.v14 ∧ a.simd.v15 = a'.simd.v15 :=
      by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    VpkFixedSaved rb0 { a with simd := b.simd } := by
  rcases h0 with ⟨p24, p25, p26, p27, p8, p9, p10, p11, p12, p13, p14, p15⟩
  rcases hx with ⟨e24, e25, e26, e27⟩; rcases hd with ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨e24.trans p24, e25.trans p25, e26.trans p26, e27.trans p27,
    hcs.d8_eq.trans (by rw [e8]; exact p8), hcs.d9_eq.trans (by rw [e9]; exact p9),
    hcs.d10_eq.trans (by rw [e10]; exact p10), hcs.d11_eq.trans (by rw [e11]; exact p11),
    hcs.d12_eq.trans (by rw [e12]; exact p12), hcs.d13_eq.trans (by rw [e13]; exact p13),
    hcs.d14_eq.trans (by rw [e14]; exact p14), hcs.d15_eq.trans (by rw [e15]; exact p15)⟩

@[expose] def calleeSave64 (spCS : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo spCS .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spCS + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x23) ∗
  ptsTo (spCS + 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spCS + 0x30#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem calleeSave64_to_uninit (spCS : BitVec 64) (rb0 : MachineRegs) :
    calleeSave64 spCS rb0 ⊢ |==> ptsToUninit spCS 64 := by
  unfold calleeSave64
  have h16 : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := fun a b => by
    rw [List.length_append, leBytes64_length, leBytes64_length]
  refine Entails.trans (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
      (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))
        (bupd_sepConj _ _))) (bupd_sepConj _ _)))
    (by rw [h16, h16, h16, h16]; exact bupd_sepConj _ _)) ?_
  conv_rhs => rw [show (64 : Nat) = 16 + (16 + (16 + 16)) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; exact Entails.rfl

set_option maxRecDepth 65536 in
private theorem step_epilogue_824 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)} {rb0 rb : MachineRegs}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_ge : 5824 ≤ rb0.sp.toNat)
    (hsp : rb.sp = ((rb0.sp - 64#64) - 4096#64) - 0x270#64) (hfs : VpkFixedSaved rb0 rb)
    (hret : (if mlkem768Incremental.validPkBytes hdr ek then rb.x0 = 0xff#64
      else (rb.x0 = 0#64 ∨ rb.x0 = 2#64)) ∧
      (rb.x0.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek) :
    let spCS := rb0.sp - 64#64; let sp := (spCS - 4096#64) - 0x270#64
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0824#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ ptsToUninit sp 4720 ∗
        calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  dsimp only; set spCS := rb0.sp - 64#64; set sp := (spCS - 4096#64) - 0x270#64
  have hspCS_nat : spCS.toNat = rb0.sp.toNat - 64 := by
    dsimp only [spCS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp_eq_sub : sp = spCS - BitVec.ofNat 64 4720 := by dsimp only [sp]; rw [BitVec.sub_sub]; rfl
  have hsp_add_cs : sp + BitVec.ofNat 64 (4096 + 624) = spCS := by
    rw [hsp_eq_sub, show (4096 + 624 : Nat) = 4720 from rfl]; exact BitVec.sub_add_cancel _ _
  have hspCS_add : spCS + 0x40#64 = rb0.sp := by dsimp only [spCS]; exact BitVec.sub_add_cancel _ _
  have hfree4720 : (StackBelow sp 1040 ∗ ptsToUninit sp 4720) = StackBelow spCS 5760 := by
    rw [hsp_eq_sub]; exact stackBelow_free_uninit (sp := spCS) (rem := 1040) (frame := 4720) (by omega)
  refine Reaches.mono_pre
    (P' := ValidatePkLoadedCtx pl ∗ (regsOwn rb ∗ StackBelow spCS 5760 ∗
      calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek))
    (by sep_rw [hfree4720]; sep_perm) ?_
  refine enter_subslice_keep_ctx (idx := 37) (start := 0x0824) (len := 0x001c)
    (bs := segEpi824.bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rw [show subAtom 37 segEpi824.bytes = segEpi824 from rfl]; dsimp only [calleeSave64]
  sym_steps 2; rw [hsp, hsp_add_cs]; sym_steps 4; rw [hspCS_add]
  apply bind_regs2; intro rbRet hrbRet
  have h64 : (StackBelow spCS 5760 ∗ calleeSave64 spCS rb0) ⊢ |==> StackBelow rb0.sp 5824 := by
    refine Entails.trans (sepConj_mono_right _ (calleeSave64_to_uninit spCS rb0)) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    rw [stackBelow_free_uninit (sp := rb0.sp) (rem := 5760) (frame := 64) (by omega)]; exact Entails.rfl
  refine Reaches.bupd_left
    (Q := StackBelow rb0.sp 5824 ∗
      (CodeAtomLoaded segEpi824 (shiftPl pl (pl.atomAddr validatePkAtom.id + 0x0824#64)) ∗
        regsOwn rbRet ∗ ValidatePkLoadedCtx pl ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek))
    (by refine Entails.trans ?_ (Entails.trans (sepConj_mono_left _ h64) (bupd_frame_r _ _))
        dsimp only [calleeSave64]; sep_perm) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEpi824 (shiftPl pl (pl.atomAddr validatePkAtom.id + 0x0824#64)) ∗
      regsOwn rbRet ∗ (ValidatePkLoadedCtx pl ∗ StackBelow rb0.sp 5824 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek))
    (by sep_perm) ?_
  have hx30 : rbRet.x30 = rb0.x30 := by subst hrbRet; rfl
  refine step_atom_pure_noReloc (atom := segEpi824) (off := 0x18) (inst := .ret (.gpr 30#5))
    (nextPc := rbRet.x30) (rb' := rbRet) (Entails.refl _) (by decide) (by decide) rfl rfl (by decide) rfl ?_
  rw [hx30]; refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbRet); refine pure_sepConj_intro_left ?_ ?_
  · subst hrbRet
    exact ⟨rfl, rfl, rfl, rfl, rfl, hfs.1, hfs.2.1, hfs.2.2.1, hfs.2.2.2.1, rfl, rfl, rfl,
      hfs.2.2.2.2.1, hfs.2.2.2.2.2.1, hfs.2.2.2.2.2.2.1, hfs.2.2.2.2.2.2.2.1,
      hfs.2.2.2.2.2.2.2.2.1, hfs.2.2.2.2.2.2.2.2.2.1, hfs.2.2.2.2.2.2.2.2.2.2.1, hfs.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hx0 : rbRet.x0 = rb.x0 := by subst hrbRet; rfl
    dsimp only [validatePkBytesSpec]; rw [hx0]
    refine Entails.trans (Entails.trans
      (Q := (CodeAtomLoaded segEpi824 (shiftPl pl (pl.atomAddr validatePkAtom.id + 0x0824#64)) ∗
        ValidatePkLoadedCtx pl) ∗ (regsOwn rbRet ∗ StackBelow rb0.sp 5824 ∗ (ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)))
      (by sep_perm) drop_pers) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hret Entails.rfl))

set_option maxRecDepth 65536 in
private theorem step_ret2_820 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)} {rb0 rb : MachineRegs}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_ge : 5824 ≤ rb0.sp.toNat)
    (hsp : rb.sp = ((rb0.sp - 64#64) - 4096#64) - 0x270#64) (hfs : VpkFixedSaved rb0 rb)
    (hfalse : mlkem768Incremental.validPkBytes hdr ek = false) :
    let spCS := rb0.sp - 64#64; let sp := (spCS - 4096#64) - 0x270#64
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0820#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ ptsToUninit sp 4720 ∗
        calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  dsimp only
  refine enter_subslice_keep_ctx (idx := 36) (start := 0x0820) (len := 0x0004)
    (bs := segMov2.bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rw [show subAtom 36 segMov2.bytes = segMov2 from rfl]; sym_steps 1
  rw [show segMov2 = subAtom 36 segMov2.bytes from rfl]
  refine exit_subslice_ctx (idx := 36) (start := 0x0820) (len := 0x0004) ?_
  apply bind_regs2; intro rb1 hrb1
  refine step_epilogue_824 hsp0_al hsp0_ge (by subst hrb1; exact hsp) (by subst hrb1; exact hfs) ?_
  subst hrb1; simp [hfalse]

set_option maxRecDepth 65536 in
theorem step_tail_81c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)} {rb0 rb : MachineRegs}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_ge : 5824 ≤ rb0.sp.toNat)
    (hsp : rb.sp = ((rb0.sp - 64#64) - 4096#64) - 0x270#64) (hfs : VpkFixedSaved rb0 rb)
    (hiff : rb.x0.truncate 32 = 0#32 ↔ mlkem768Incremental.validPkBytes hdr ek = true) :
    let spCS := rb0.sp - 64#64; let sp := (spCS - 4096#64) - 0x270#64
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x081c#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ ptsToUninit sp 4720 ∗
        calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  dsimp only
  refine enter_subslice_keep_ctx (idx := 35) (start := 0x081c) (len := 0x002c)
    (bs := segTail81c.bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rw [show subAtom 35 segTail81c.bytes = segTail81c from rfl]; sym_branch hb
  · have htrue : mlkem768Incremental.validPkBytes hdr ek = true := hiff.mp (beq_iff_eq.mp hb)
    sym_steps 2; apply bind_regs2; intro rb1 hrb1
    rw [show segTail81c = subAtom 35 segTail81c.bytes from rfl]
    refine exit_subslice_ctx (idx := 35) (start := 0x081c) (len := 0x0008) ?_
    refine step_epilogue_824 hsp0_al hsp0_ge (by subst hrb1; exact hsp) (by subst hrb1; exact hfs) ?_
    subst hrb1; simp [htrue]
  · have hfalse : mlkem768Incremental.validPkBytes hdr ek = false := by
      cases hv : mlkem768Incremental.validPkBytes hdr ek
      · rfl
      · exact absurd (beq_iff_eq.mpr (hiff.mpr hv)) (by simp [hb])
    rw [show segTail81c = subAtom 35 segTail81c.bytes from rfl]
    refine exit_subslice_ctx (idx := 35) (start := 0x081c) (len := 0x0004) ?_
    exact step_ret2_820 hsp0_al hsp0_ge hsp hfs hfalse

/-! ## 3. Pure Byte-Splitting, `ccmp` Flag, & `uninitChain` Lemmas -/

private theorem eq_leBytes64_pair {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    bs = leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 8) := by
  rw [leBytes64_word64OfBytesLE (by omega), leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (l := bs.drop 8) (by simp [hlen])]
  exact (List.take_append_drop 8 bs).symm

private theorem word64_drop16 {bs : List (BitVec 8)} (off : Nat) :
    word64OfBytesLE (bs.drop 16) off = word64OfBytesLE bs (16 + off) := by
  have hg : ∀ j < 8, (bs.drop 16).getD (off + j) 0#8 = bs.getD (16 + off + j) 0#8 := fun j _ => by
    simp [List.getD_eq_getElem?_getD, Nat.add_assoc]
  have hg0 := hg 0 (by decide); simp only [Nat.add_zero] at hg0
  dsimp only [word64OfBytesLE, word32OfBytesLE]
  rw [hg0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
      hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]

private theorem word64_take16 {bs : List (BitVec 8)} {off : Nat}
    (hoff : off + 8 ≤ 16) (hlen : 16 ≤ bs.length) :
    word64OfBytesLE (bs.take 16) off = word64OfBytesLE bs off := by
  have hg : ∀ j < 8, (bs.take 16).getD (off + j) 0#8 = bs.getD (off + j) 0#8 := fun j _ => by
    simp [List.getD_eq_getElem?_getD, show off + j < 16 by omega, show off + j < bs.length by omega]
  have hg0 := hg 0 (by decide); simp only [Nat.add_zero] at hg0
  dsimp only [word64OfBytesLE, word32OfBytesLE]
  rw [hg0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
      hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]

private theorem ccmp3_ne_iff (d0 e0 d1 e1 d2 e2 d3 e3 : BitVec 64) :
    let ps1 := if d0 == e0 then
      Carbon.subPState d1 e1 else Arm64.PState.ofBits4 0#4
    let ps2 := if Arm64.ConditionHolds .EQ ps1 then
      Carbon.subPState d2 e2 else Arm64.PState.ofBits4 0#4
    let ps3 := if Arm64.ConditionHolds .EQ ps2 then
      Carbon.subPState d3 e3 else Arm64.PState.ofBits4 0#4
    Arm64.ConditionHolds .NE ps3 = !((d0 == e0) && (d1 == e1) && (d2 == e2) && (d3 == e3)) := by
  have heq0 : Arm64.ConditionHolds .EQ (Arm64.PState.ofBits4 0#4) = false := rfl
  have hne0 : Arm64.ConditionHolds .NE (Arm64.PState.ofBits4 0#4) = true := rfl
  dsimp only
  by_cases h0 : (d0 == e0) = true <;> by_cases h1 : (d1 == e1) = true <;>
    by_cases h2 : (d2 == e2) = true <;>
    simp [h0, h1, h2, heq0, hne0, bne, Carbon.conditionHolds_EQ_subPState, Carbon.conditionHolds_NE_subPState]

private theorem sha3_256List_len (m : List (BitVec 8)) : (sha3_256List m).length = 32 := (sha3_256 m).2
attribute [local irreducible] sha3_256List

@[expose] def natSum : List Nat → Nat | [] => 0 | n :: ns => n + natSum ns

@[expose] def uninitChain : BitVec 64 → List Nat → SepProp
  | _, [] => emp | p, [n] => ptsToUninit p n
  | p, n :: m :: ns => ptsToUninit p n ∗ uninitChain (p + BitVec.ofNat 64 n) (m :: ns)

theorem ptsToUninit_eq_uninitChain :
    ∀ (ns : List Nat) (base : BitVec 64) (total : Nat), total = natSum ns → natSum ns ≤ 2 ^ 64 →
      ptsToUninit base total = uninitChain base ns
  | [], _, _, rfl, _ => by simp [natSum, uninitChain]
  | [n], _, _, rfl, _ => by simp [natSum, uninitChain]
  | n :: m :: ns, base, _, rfl, hb => by
    rw [show natSum (n :: m :: ns) = n + natSum (m :: ns) from rfl] at hb ⊢
    rw [ptsToUninit_add hb, ptsToUninit_eq_uninitChain (m :: ns) (base + BitVec.ofNat 64 n) (natSum (m :: ns)) rfl (by omega), uninitChain]

/-! ## 4. Prologue, Length Checks, `SHA3-256` Hash Check, & `.rodata` Load (`+0x0000 .. +0x00d8`) -/

theorem writeVReg_0 (r : MachineRegs) (v : BitVec 128) :
    r.writeVReg128 (0#5 : Arm64.VReg) v = { r with simd := { r.simd with v0 := v } } := rfl
theorem writeVReg_1 (r : MachineRegs) (v : BitVec 128) :
    r.writeVReg128 (1#5 : Arm64.VReg) v = { r with simd := { r.simd with v1 := v } } := rfl

theorem step_atom_eval {onExit : ProcessOutcome → Prop} {C R : SepProp} [SepPersistent C]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : BitVec 64}
    {inst : Arm64.Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : C ⊢ CodeAtomLoaded atom pl)
    (heval : Carbon.evalPureInstr? (pl.atomAddr atom.id + off) inst rb =
      some ((pl.atomAddr atom.id + off) + 4#64, rb'))
    (hoff_al : off.toNat % 4 = 0 := by decide) (hoff_bnd : off.toNat + 4 ≤ atom.bytes.length := by decide)
    (hrel : Carbon.ObjLink.relocSiteAt atom.relocs off.toNat = none := by rfl)
    (hal_atom : Nat.max atom.align 4 % 4 = 0 := by rfl)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off.toNat) = some inst := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + (off + 4#64)) (C ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + off) (C ∗ regsOwn rb ∗ R) post := by
  have hbvo : BitVec.ofNat 64 off.toNat = off := by simp
  rw [← hbvo] at heval ⊢
  refine step_atom_pure_noReloc hcode hoff_al hoff_bnd hrel hal_atom hdec heval ?_
  rw [hbvo, BitVec.add_assoc]; exact hcont

private theorem evalPure_ccmp64_eq (pc : BitVec 64) (rn rm : BitVec 5) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0#4 .EQ) rb =
      some (pc + 4#64, { rb with pstate := (if Arm64.ConditionHolds .EQ rb.pstate then
        Carbon.subPState (rb.readReg64 (.gpr rn)) (rb.readReg64 (.gpr rm))
        else Arm64.PState.ofBits4 0#4) }) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalCondComparePure]
  cases Arm64.ConditionHolds .EQ rb.pstate <;> rfl

set_option maxHeartbeats 380000 in
set_option maxRecDepth 65536 in
private theorem step_hash_check {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr spCS sp : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek h0 h1 h2 h3 : List (BitVec 8)}
    {rb0 rb : MachineRegs}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_ge : 5824 ≤ rb0.sp.toNat)
    (hsp_va : sp.toNat + 4784 ≤ 2 ^ 64) (hsp_al : sp.toNat % 16 = 0)
    (hsp_g : (spCS - 4096#64) - 0x270#64 = sp) (hspCS_g : rb0.sp - 64#64 = spCS)
    (hsp1250 : spCS - 0x20#64 = sp + 0x1250#64) (hsp1260 : spCS - 0x10#64 = sp + 0x1260#64)
    (hhdr : hdr.length = 64) (hek : ek.length = 1152)
    (hh2_len : h2.length = 16) (hh3_len : h3.length = 16)
    (hexp32 : h2 ++ h3 = (hdr.drop 32).take 32)
    (hhdr_pts : ptsTo hdrPtr dqHdr hdr =
      (ptsTo hdrPtr dqHdr h0 ∗ ptsTo (hdrPtr + 0x10#64) dqHdr h1 ∗
       ptsTo (hdrPtr + 0x20#64) dqHdr h2 ∗ ptsTo (hdrPtr + 0x30#64) dqHdr h3))
    (hrb_sp : rb.sp = sp) (hfs : VpkFixedSaved rb0 rb)
    (hx19 : rb.x19 = hdrPtr) (hx20 : rb.x20 = sp + 0x4b0#64)
    (hx22 : rb.x22 = sp + 0xab0#64) (hx23 : rb.x23 = sp + 0x10#64) (hx29 : rb.x29 = spCS)
    (hcont : ∀ rb' : MachineRegs,
      let ek0 := (ek.drop 0).take 384; let ek1 := (ek.drop 384).take 384; let ek2 := (ek.drop 768).take 384
      5824 ≤ rb0.sp.toNat → sp.toNat + 4784 ≤ 2 ^ 64 → sp.toNat % 16 = 0 →
      hdr.length = 64 → ek.length = 1152 →
      sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32 →
      rb'.sp = sp → VpkFixedSaved rb0 rb' →
      rb'.x8 = 0#64 → rb'.x9 = sp + 0x10#64 → rb'.x19 = sp + 0x490#64 →
      rb'.x20 = sp + 0x4b0#64 → rb'.x21 = sp + 0xab0#64 → rb'.x22 = sp + 0xab0#64 →
      rb'.simd.v0 = dup4x32 0xfffc0000#32 → rb'.simd.v1 = dup8x16 0x0d01#16 → rb'.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr validatePkAtom.id + 0x00d8#64)
        (ValidatePkLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
          ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
          ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
          ptsToUninit (sp + 0x4b0#64) 512 ∗ ptsToUninit (sp + 0x6b0#64) 512 ∗
          ptsToUninit (sp + 0x8b0#64) 512 ∗ ptsToUninit (sp + 0xab0#64) 512 ∗
          ptsToUninit (sp + 0xcb0#64) 672 ∗ ptsToUninit (sp + 0xf50#64) 384 ∗
          ptsToUninit (sp + 0x10d0#64) 384 ∗ ptsToUninit (sp + 0x1250#64) 32)
        (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek)) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x008c#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
        ptsTo (sp + 0x4b0#64) .full
          (keccakSlicePairBytes (sp + 0x10#64) (ek.length + (hdr.take 32).length) (sp + 0x10#64) (ek.length + (hdr.take 32).length)) ∗
        ptsTo (sp + 0x10#64) .full (ek ++ hdr.take 32) ∗
        ptsTo (sp + 0x1250#64) .full (sha3_256List (ek ++ hdr.take 32)) ∗
        ptsTo (sp + 0xab0#64) .full (sha3_256List (ek ++ hdr.take 32)) ∗
        ptsTo hdrPtr dqHdr h0 ∗ ptsTo (hdrPtr + 0x10#64) dqHdr h1 ∗
        ptsTo (hdrPtr + 0x20#64) dqHdr h2 ∗ ptsTo (hdrPtr + 0x30#64) dqHdr h3 ∗
        ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗ ptsToUninit (sp + 0x4d0#64) 480 ∗
        ptsToUninit (sp + 0x6b0#64) 512 ∗ ptsToUninit (sp + 0x8b0#64) 512 ∗
        ptsToUninit (sp + 0xad0#64) 480 ∗ ptsToUninit (sp + 0xcb0#64) 672 ∗
        ptsToUninit (sp + 0xf50#64) 384 ∗ ptsToUninit (sp + 0x10d0#64) 384)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  set digest := sha3_256List (ek ++ hdr.take 32)
  have hdig_len : digest.length = 32 := sha3_256List_len _
  have hexp_len : ((hdr.drop 32).take 32).length = 32 := by simp [hhdr]
  have hdig_split : ptsTo (sp + 0x1250#64) .full digest =
      (ptsTo (spCS - 0x20#64) .full (leBytes64 (word64OfBytesLE digest 0) ++ leBytes64 (word64OfBytesLE digest 8)) ∗
       ptsTo (spCS - 0x10#64) .full (leBytes64 (word64OfBytesLE digest 16) ++ leBytes64 (word64OfBytesLE digest 24))) := by
    have hs : digest = digest.take 16 ++ digest.drop 16 := (List.take_append_drop 16 digest).symm
    have ht16 : digest.take 16 = leBytes64 (word64OfBytesLE digest 0) ++ leBytes64 (word64OfBytesLE digest 8) := by
      rw [eq_leBytes64_pair (bs := digest.take 16) (by simp [hdig_len]),
          word64_take16 (by decide) (by omega), word64_take16 (by decide) (by omega)]
    have hd16 : digest.drop 16 = leBytes64 (word64OfBytesLE digest 16) ++ leBytes64 (word64OfBytesLE digest 24) := by
      rw [eq_leBytes64_pair (bs := digest.drop 16) (by simp [hdig_len]), word64_drop16 0, word64_drop16 8]
    conv_lhs => rw [hs, ht16, hd16]
    rw [ptsTo_append (by simp [leBytes64_length]), List.length_append, leBytes64_length, leBytes64_length, hsp1250, hsp1260]
    simp only [BitVec.add_assoc]; rfl
  have hh2_pair : h2 = leBytes64 (word64OfBytesLE ((hdr.drop 32).take 32) 0) ++
      leBytes64 (word64OfBytesLE ((hdr.drop 32).take 32) 8) := by
    rw [eq_leBytes64_pair hh2_len, show h2 = ((hdr.drop 32).take 32).take 16 by rw [← hexp32, List.take_left' hh2_len],
        word64_take16 (by decide) (by omega), word64_take16 (by decide) (by omega)]
  have hh3_pair : h3 = leBytes64 (word64OfBytesLE ((hdr.drop 32).take 32) 16) ++
      leBytes64 (word64OfBytesLE ((hdr.drop 32).take 32) 24) := by
    rw [eq_leBytes64_pair hh3_len, show h3 = ((hdr.drop 32).take 32).drop 16 by rw [← hexp32, List.drop_left' hh2_len],
        word64_drop16 0, word64_drop16 8]
  have hrb_eta : rb =
      { rb with x19 := hdrPtr, x20 := sp + 0x4b0#64, x22 := sp + 0xab0#64,
                x23 := sp + 0x10#64, x29 := spCS, sp := sp } := by
    cases rb; dsimp only at hx19 hx20 hx22 hx23 hx29 hrb_sp; subst hx19 hx20 hx22 hx23 hx29 hrb_sp; rfl
  rw [hrb_eta]; sep_rw [hdig_split]; rw [hh2_pair, hh3_pair]
  sym_steps 5
  refine step_atom_eval vpk_code (evalPure_ccmp64_eq _ 10#5 11#5 _) (hcont := ?_)
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
  refine step_atom_eval vpk_code (evalPure_ccmp64_eq _ 8#5 12#5 _) (hcont := ?_)
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
  refine step_atom_eval vpk_code (evalPure_ccmp64_eq _ 9#5 13#5 _) (hcont := ?_)
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
  rw [← hh2_pair, ← hh3_pair]
  sep_rw [hhdr_pts.symm, hdig_split.symm]
  sym_branch hb_hash
  · rw [ccmp3_ne_iff, Bool.not_eq_true'] at hb_hash
    have hhash_ne : digest ≠ (hdr.drop 32).take 32 := by
      intro heq; have ⟨w0, w8, w16, w24⟩ := (eq32_iff_four_word64 hdig_len hexp_len).mp heq
      simp [w0, w8, w16, w24] at hb_hash
    apply bind_regs2; intro rbE3 hrbE3
    sep_rw [ptsTo_to_uninit (sp + 0x10#64) (ek ++ hdr.take 32) 1184 (by simp [hek, hhdr]),
      ptsTo_to_uninit (sp + 0x4b0#64) _ 32
        (keccakSlicePairBytes_length (sp + 0x10#64) (ek.length + (hdr.take 32).length) (sp + 0x10#64) (ek.length + (hdr.take 32).length)),
      ptsTo_to_uninit (sp + 0xab0#64) digest 32 hdig_len,
      ptsTo_to_uninit (sp + 0x1250#64) digest 32 hdig_len]
    have h4720_all := ptsToUninit_eq_uninitChain
      [16, 1184, 32, 480, 512, 512, 32, 480, 672, 384, 384, 32] sp 4720 rfl (by decide)
    dsimp only [uninitChain] at h4720_all
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h4720_all
    sep_rw [← h4720_all]; subst hsp_g hspCS_g
    exact flip Reaches.mono_pre (step_ret2_820 (rb := rbE3) hsp0_al hsp0_ge (by subst hrbE3; rfl)
      (by subst hrbE3; exact hfs) (validPkBytes_false_of_hash_ne hhash_ne)) (by sep_perm)
  · rw [ccmp3_ne_iff, Bool.not_eq_false'] at hb_hash
    simp only [Bool.and_eq_true, beq_iff_eq] at hb_hash
    have hhash : digest = (hdr.drop 32).take 32 :=
      (eq32_iff_four_word64 hdig_len hexp_len).mpr ⟨hb_hash.1.1.1, hb_hash.1.1.2, hb_hash.1.2, hb_hash.2⟩
    sym_steps 3
    refine step_atom_eval vpk_code (evalPure_mvni4s_msl16_3 _ 0#5 _) (hcont := ?_); dsimp only [writeVReg_0]
    refine step_atom_eval vpk_code (evalPure_dup8h _ 10#5 1#5 _) (hcont := ?_)
    rw [show Arm64.Reg.fromZRBits 10#5 = .gpr 10#5 from rfl]
    simp only [writeVReg_1, MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
    sym_steps 5
    apply bind_regs2; intro rb0d8 hrb0d8
    set ek0 := (ek.drop 0).take 384; set ek1 := (ek.drop 384).take 384; set ek2 := (ek.drop 768).take 384
    have hek0_l : ek0.length = 384 := by simp [ek0, hek]
    have hek1_l : ek1.length = 384 := by simp [ek1, hek]
    have hek2_l : ek2.length = 384 := by simp [ek2, hek]
    have hek_split3 : ek = ek0 ++ ek1 ++ ek2 := by
      have hd2 : (ek.drop 384).drop 384 = ek2 := by
        dsimp only [ek2]; rw [List.drop_drop]; symm; exact List.take_of_length_le (by simp [hek])
      rw [show ek0 = ek.take 384 by simp [ek0], ← hd2, List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hmsg_split4 : ptsTo (sp + 0x10#64) .full (ek ++ hdr.take 32) =
        (ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
         ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32)) := by
      conv_lhs => rw [hek_split3]; simp only [List.append_assoc]
      repeat rw [ptsTo_append (by simp [hek0_l, hek1_l, hek2_l, hhdr])]
      simp only [hek0_l, hek1_l, hek2_l, BitVec.add_assoc]; rfl
    sep_rw [hmsg_split4,
      ptsTo_to_uninit (sp + 0x4b0#64) _ 32
        (keccakSlicePairBytes_length (sp + 0x10#64) (ek.length + (hdr.take 32).length) (sp + 0x10#64) (ek.length + (hdr.take 32).length)),
      sp_uninit_merge sp 0x4b0 32 480 0x4d0 512,
      ptsTo_to_uninit (sp + 0xab0#64) digest 32 hdig_len,
      sp_uninit_merge sp 0xab0 32 480 0xad0 512,
      ptsTo_to_uninit (sp + 0x1250#64) digest 32 hdig_len]
    exact flip Reaches.mono_pre (hcont rb0d8 hsp0_ge hsp_va hsp_al hhdr hek hhash
      (by subst hrb0d8; rfl) (by subst hrb0d8; exact hfs)
      (by subst hrb0d8; rfl) (by subst hrb0d8; rfl) (by subst hrb0d8; rfl)
      (by subst hrb0d8; rfl) (by subst hrb0d8; rfl) (by subst hrb0d8; rfl)
      (by subst hrb0d8; rfl) (by subst hrb0d8; dsimp only; decide)
      (by subst hrb0d8; dsimp only; decide)) (by sep_perm)

set_option maxHeartbeats 380000 in
set_option maxRecDepth 65536 in
theorem step_prologue_hash {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)} {rb0 : MachineRegs}
    (hpl : ValidatePkPlacement pl) (hk : KeccakNeonContracts pl) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 64#64; let sp := (spCS - 4096#64) - 0x270#64
      let ek0 := (ek.drop 0).take 384; let ek1 := (ek.drop 384).take 384; let ek2 := (ek.drop 768).take 384
      5824 ≤ rb0.sp.toNat → sp.toNat + 4784 ≤ 2 ^ 64 → sp.toNat % 16 = 0 →
      hdr.length = 64 → ek.length = 1152 →
      sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32 →
      rb.sp = sp → VpkFixedSaved rb0 rb →
      rb.x8 = 0#64 → rb.x9 = sp + 0x10#64 → rb.x19 = sp + 0x490#64 →
      rb.x20 = sp + 0x4b0#64 → rb.x21 = sp + 0xab0#64 → rb.x22 = sp + 0xab0#64 →
      rb.simd.v0 = dup4x32 0xfffc0000#32 → rb.simd.v1 = dup8x16 0x0d01#16 → rb.simd.v6 = cst3bc0Vec →
      Reaches onExit (pl.atomAddr validatePkAtom.id + 0x00d8#64)
        (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
          ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
          ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
          ptsToUninit (sp + 0x4b0#64) 512 ∗ ptsToUninit (sp + 0x6b0#64) 512 ∗
          ptsToUninit (sp + 0x8b0#64) 512 ∗ ptsToUninit (sp + 0xab0#64) 512 ∗
          ptsToUninit (sp + 0xcb0#64) 672 ∗ ptsToUninit (sp + 0xf50#64) 384 ∗
          ptsToUninit (sp + 0x10d0#64) 384 ∗ ptsToUninit (sp + 0x1250#64) 32)
        (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek)) :
    Reaches onExit (pl.atomAddr validatePkAtom.id)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 5824 ∗
        (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek).pre rb0)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  dsimp only [validatePkBytesSpec]
  refine Reaches.mono_pre
    (P' := ⌜5824 ≤ rb0.sp.toNat⌝ ∗
      (⌜rb0.x0 = hdrPtr ∧ rb0.x1 = BitVec.ofNat 64 hdr.length ∧ rb0.x2 = ekPtr ∧
        rb0.x3 = BitVec.ofNat 64 ek.length ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
      (ValidatePkLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 5824 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)))
    (by refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (stackBelow_sp_bound rb0.sp 5824)))) ?_; sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => Reaches.pure_left fun ⟨hx0_in, hx1_in, hx2_in, hx3_in, hhdr_va, hek_va⟩ => ?_
  have hsp0_lt : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
  let spCS := rb0.sp - 64#64; let sp := (spCS - 4096#64) - 0x270#64
  have hspCS_nat : spCS.toNat = rb0.sp.toNat - 64 := by
    dsimp only [spCS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_nat : (spCS - 4096#64).toNat = spCS.toNat - 4096 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hspCS_nat]; omega
  have hsp_nat : sp.toNat = spCS.toNat - 4720 := by
    dsimp only [sp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp1_nat]; omega
  have hspCS_al : spCS.toNat % 16 = 0 := by rw [hspCS_nat]; omega
  have hsp_al : sp.toNat % 16 = 0 := by rw [hsp_nat, hspCS_nat]; omega
  have hsp_va : sp.toNat + 4784 ≤ 2 ^ 64 := by rw [hsp_nat, hspCS_nat]; omega
  sym_stack_alloc 64
  have hcs_split := ptsToUninit_eq_uninitChain [16, 16, 16, 16] (rb0.sp - 64#64) 64 rfl (by decide)
  dsimp only [uninitChain] at hcs_split; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hcs_split
  rw [show rb0.sp - BitVec.ofNat 64 64 = rb0.sp - 64#64 from rfl]; sep_rw [hcs_split]; sym_steps 5
  apply bind_regs2; intro rbCS hrbCS
  have hrbCS_sp : rbCS.sp = spCS := by subst hrbCS; rfl
  refine Reaches.mono_pre
    (P' := ValidatePkLoadedCtx pl ∗ regsOwn rbCS ∗ StackBelow rbCS.sp 5760 ∗
      (calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek))
    (by rw [hrbCS_sp]; dsimp only [calleeSave64, spCS]; sep_perm) ?_
  refine probe_validate_pk_bytes vpk_code (by rw [hrbCS_sp]; exact hspCS_al) (by decide : 4096 ≤ 5760) ?_
  rw [hrbCS_sp]
  refine Reaches.mono_pre
    (P' := ⌜624 ≤ (spCS - 4096#64).toNat⌝ ∗
      (ValidatePkLoadedCtx pl ∗ regsOwn { rbCS with sp := spCS - 4096#64 } ∗
        StackBelow sp 1040 ∗ ptsToUninit sp 624 ∗ ptsToUninit (spCS - 4096#64) 4096 ∗
        calleeSave64 spCS rb0 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek))
    (by refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (stackBelow_alloc (sp := spCS - 4096#64) (cap := 1664) (frame := 624) (by decide))))) ?_
        sep_perm) ?_
  refine Reaches.pure_left fun h624 => ?_
  have h4720_merge : (ptsToUninit sp 624 ∗ ptsToUninit (spCS - 4096#64) 4096) = ptsToUninit sp 4720 := by
    rw [show (4720 : Nat) = 624 + 4096 from rfl, ptsToUninit_add (by decide),
        show sp + BitVec.ofNat 64 624 = spCS - 4096#64 by dsimp only [sp]; exact BitVec.sub_add_cancel _ _]
  sep_rw [h4720_merge]; subst hrbCS
  dsimp only [sp, spCS] at hspCS_nat hsp1_nat hsp_nat hspCS_al hsp_al hsp_va hrbCS_sp hcont ⊢
  clear h624 h4720_merge hrbCS_sp hcs_split sp spCS
  sym_steps 4
  generalize hsp_g : ((rb0.sp - 64#64) - 4096#64) - 0x270#64 = sp at hsp_nat hsp_al hsp_va hcont ⊢
  generalize hspCS_g : rb0.sp - 64#64 = spCS at hspCS_nat hsp1_nat hsp_nat hspCS_al hsp_g hcont ⊢
  sym_branch hb_hdr
  · have hne64 : hdr.length ≠ 64 := by intro heq; rw [hx1_in, heq] at hb_hdr; revert hb_hdr; decide
    apply bind_regs2; intro rbE1 hrbE1; subst hsp_g hspCS_g
    refine flip Reaches.mono_pre (step_epilogue_824 (rb := rbE1) hsp0_al hsp0_ge
      (by subst hrbE1; rfl) (by subst hrbE1; exact vpkFixedSaved_refl rb0) ?_) (by sep_perm)
    subst hrbE1; simp [validPkBytes_false_of_hdr_ne hne64]
  · have hhdr : hdr.length = 64 := (ofNat64_eq_64_iff (by omega)).mp (by rwa [hx1_in, bne_eq_false_iff_eq] at hb_hdr)
    sym_steps 1; sym_branch hb_ek
    · have hne1152 : ek.length ≠ 1152 := by intro heq; rw [hx3_in, heq] at hb_ek; revert hb_ek; decide
      apply bind_regs2; intro rbE2 hrbE2; subst hsp_g hspCS_g
      refine flip Reaches.mono_pre (step_epilogue_824 (rb := rbE2) hsp0_al hsp0_ge
        (by subst hrbE2; rfl) (by subst hrbE2; exact vpkFixedSaved_refl rb0) ?_) (by sep_perm)
      subst hrbE2; simp [validPkBytes_false_of_ek_ne hne1152]
    · have hek : ek.length = 1152 := (ofNat64_eq_1152_iff (by omega)).mp (by rwa [hx3_in, bne_eq_false_iff_eq] at hb_ek)
      have hsplit_init := ptsToUninit_eq_uninitChain
        [16, 1152, 16, 16, 8, 8, 8, 8, 480, 512, 512, 32, 480, 672, 384, 384, 32] sp 4720 rfl (by decide)
      dsimp only [uninitChain] at hsplit_init
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hsplit_init
      sep_rw [hsplit_init]; sym_steps 4; rw [hx0_in, hx2_in]
      have hven048 := hpl.ven_048
      have hmc0_pure : ek.length = (0x480#64 : BitVec 64).toNat ∧
          (sp + 0x10#64).toNat + (0x480#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          ekPtr.toNat + (0x480#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
        ⟨hek, sp_off_va 0x10 1152 hsp_va, by change ekPtr.toNat + 1152 ≤ 2 ^ 64; omega⟩
      sym_call (vpk_memcpy_uninit_ok hpl dqEk ek)
      have hfs := vpkFixedSaved_call (vpkFixedSaved_refl rb0) hcs
      set h0 := hdr.take 16; set h1 := (hdr.drop 16).take 16
      set h2 := (hdr.drop 32).take 16; set h3 := (hdr.drop 48).take 16
      have hh0_len : h0.length = 16 := by simp [h0, hhdr]
      have hh1_len : h1.length = 16 := by simp [h1, hhdr]
      have hh2_len : h2.length = 16 := by simp [h2, hhdr]
      have hh3_len : h3.length = 16 := by simp [h3, hhdr]
      have hhdr32 : h0 ++ h1 = hdr.take 32 := by dsimp only [h0, h1]; rw [← List.take_add]
      have hexp32 : h2 ++ h3 = (hdr.drop 32).take 32 := by
        dsimp only [h2, h3]; rw [show hdr.drop 48 = (hdr.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
      have hhdr_full : hdr = h0 ++ h1 ++ h2 ++ h3 := by
        rw [hhdr32, List.append_assoc _ h2 h3, hexp32, List.take_of_length_le (l := hdr.drop 32) (by simp [hhdr])]
        exact (List.take_append_drop 32 hdr).symm
      have hhdr_pts : ptsTo hdrPtr dqHdr hdr =
          (ptsTo hdrPtr dqHdr h0 ∗ ptsTo (hdrPtr + 0x10#64) dqHdr h1 ∗
           ptsTo (hdrPtr + 0x20#64) dqHdr h2 ∗ ptsTo (hdrPtr + 0x30#64) dqHdr h3) := by
        conv_lhs => rw [hhdr_full]; simp only [List.append_assoc]
        repeat rw [ptsTo_append (by simp [hh0_len, hh1_len, hh2_len, hh3_len])]
        simp only [hh0_len, hh1_len, hh2_len, BitVec.add_assoc]; rfl
      have hsp1250 : spCS - 0x20#64 = sp + 0x1250#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hsp_nat, hspCS_nat]; omega
      have hsp1260 : spCS - 0x10#64 = sp + 0x1260#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hsp_nat, hspCS_nat]; omega
      sep_rw [hhdr_pts]; rw [← hsp1250]; sym_steps 15
      rw [hsp1250, readSlice_zero_full (show (h0 ++ h1).length = 32 by simp [hh0_len, hh1_len]),
          leBytes128_pair_0 hh0_len hh1_len, leBytes128_pair_16 hh0_len hh1_len]
      have hmerge_msg : (ptsTo (sp + 0x10#64) .full ek ∗ ptsTo (sp + 0x490#64) .full h0 ∗ ptsTo (sp + 0x4a0#64) .full h1) =
          ptsTo (sp + 0x10#64) .full (ek ++ hdr.take 32) := by
        rw [← hhdr32, ← List.append_assoc, ptsTo_append (by simp [hek, hh0_len, hh1_len]),
            ptsTo_append (by simp [hek, hh0_len]), List.length_append, hek, hh0_len]
        simp only [BitVec.add_assoc]; sep_perm
      have hmerge_desc :
          (ptsTo (sp + 0x4b0#64) .full (leBytes64 (sp + 0x10#64)) ∗ ptsTo (sp + 0x4b8#64) .full (leBytes64 0x4a0#64) ∗
           ptsTo (sp + 0x4c0#64) .full (leBytes64 (sp + 0x10#64)) ∗ ptsTo (sp + 0x4c8#64) .full (leBytes64 0x4a0#64)) =
          ptsTo (sp + 0x4b0#64) .full
            (keccakSlicePairBytes (sp + 0x10#64) (ek.length + (hdr.take 32).length) (sp + 0x10#64) (ek.length + (hdr.take 32).length)) := by
        rw [show ek.length + (hdr.take 32).length = 1184 by simp [hek, hhdr]]; unfold keccakSlicePairBytes
        simp only [List.append_assoc]; repeat rw [ptsTo_append (by simp [leBytes64_length])]
        simp only [leBytes64_length, BitVec.add_assoc]; rfl
      sep_rw [hmerge_msg, hmerge_desc,
        ptsTo_to_uninit (sp + 0x1250#64) (leBytes128 0#128 ++ leBytes128 0#128) 32 (by simp [leBytes128_length])]
      have hven088 := hpl.ven_088
      have hk_va := sp_off_va 0x10 1184 hsp_va
      have hk_pure : ek.length + (hdr.take 32).length < 2 ^ 32 ∧
          (sp + 0x10#64).toNat + (ek.length + (hdr.take 32).length) ≤ 2 ^ 64 := by
        rw [show ek.length + (hdr.take 32).length = 1184 by simp [hek, hhdr]]; exact ⟨by decide, hk_va⟩
      sym_call (vpk_keccak_single_ok hk .full .full (sp + 0x10#64) (ek ++ hdr.take 32))
      have hfs := vpkFixedSaved_call hfs hcs
      apply bind_regs2; intro rbK hrbK
      exact flip Reaches.mono_pre (step_hash_check (rb := rbK) hsp0_al hsp0_ge hsp_va hsp_al hsp_g hspCS_g
        hsp1250 hsp1260 hhdr hek hh2_len hh3_len hexp32 hhdr_pts
        (by subst hrbK; rfl) (by subst hrbK; exact hfs)
        (by subst hrbK; rfl) (by subst hrbK; rfl) (by subst hrbK; rfl) (by subst hrbK; rfl) (by subst hrbK; rfl)
        hcont) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps
