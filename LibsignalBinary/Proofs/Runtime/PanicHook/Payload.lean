/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.ABI.RodataReloc
import ProofLib.Arm64.ABI.FrameAuto
import GeneratedLean.VDec.PhV5StaticStrGetDecomp
import GeneratedLean.VDec.PhV5StringTypeIdDecomp
import GeneratedLean.VDec.PhV5StrTypeIdDecomp
import GeneratedLean.VDec.PhV5PayloadAsStrDecomp
import GeneratedLean.VDec.PhV5StringWriteStrDecomp
import GeneratedLean.VDec.PhV5FmtStrPayloadGetDecomp

/-!
# Panic Payload Materialization (`LibsignalBinary.Proofs.Runtime.PanicHook.Payload`)

Clean-room ProofLib V5 proofs for the 6 PanicHook/Runtime payload atoms:
Tier 1 (`BufReaches`): `StaticStrPayload::get`, `<&str as Any>::type_id`, `<String as Any>::type_id`.
Tier 0 (`MidProg`): `payload_as_str`, `<String as fmt::Write>::write_str`, `FormatStringPayload::get`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHook.Payload

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded SepPersistent SepProp
  bupd_frame_l bupd_frame_r emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_nil ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro)
open AtomSep.ObjLink (AtomId LinkPlacement ObjDataAtom)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_noCallRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (doReserveFreshSpec rawVecGrowCapGen rawVecGrowCapGen_eq_u8 rawVecGrowCapGen_ge_req)
open LibsignalBinary.Generated.PanicHook (cst16_off90Atom cst16_offa0Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_360Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom)
open GeneratedLean.VDec.PhV5StrTypeIdDecomp (phStrTypeId_hints phStrTypeId_l2 phStrTypeId_lowerSound)
open GeneratedLean.VDec.PhV5StringTypeIdDecomp (phStringTypeId_hints phStringTypeId_l2 phStringTypeId_lowerSound)
open GeneratedLean.VDec.PhV5PayloadAsStrDecomp (phPayloadAsStr_cc phPayloadAsStr_hints phPayloadAsStr_l1 phPayloadAsStr_no_tpidr)
open GeneratedLean.VDec.PhV5StringWriteStrDecomp (phStringWriteStr_ccTable phStringWriteStr_hints phStringWriteStr_l2 phStringWriteStr_lowerSoundWith)
open GeneratedLean.VDec.PhV5FmtStrPayloadGetDecomp (phFmtStrPayloadGet_ccTable phFmtStrPayloadGet_hints phFmtStrPayloadGet_l2 phFmtStrPayloadGet_lowerSoundWith)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

/-- Transparent aliases for the 6 verified payload atoms and `RawVec::do_reserve_and_handle`. -/
abbrev staticStrGetAtom := LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
abbrev strTypeIdAtom := LibsignalBinary.Generated.PanicHook.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom
abbrev stringTypeIdAtom := LibsignalBinary.Generated.PanicHook.rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom
abbrev payloadAsStrAtom := LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom
abbrev stringWriteStrAtom := LibsignalBinary.Generated.PanicHook.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
abbrev fmtStrPayloadGetAtom := LibsignalBinary.Generated.PanicHook.rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
abbrev doReserveAtom := LibsignalBinary.Generated.PanicHook.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom

/-! ## 0. Shared Register, Framing, & V5 Bridge Helpers -/
private abbrev mkRegs : List (BitVec 64) → MachineRegs
  | [x0] => { x0 } | [x0, x1] => { x0, x1 } | [x0, x1, x2] => { x0, x1, x2 } | [x0, x1, x2, x3] => { x0, x1, x2, x3 } | [x0, x1, x2, x3, x4] => { x0, x1, x2, x3, x4 } | _ => {}
private abbrev v4OfAbi (ccId nArgs nRets : Nat) (sp : AbiSpec) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec ccId nArgs nRets (fun xs => sp.pre (mkRegs xs)) (fun xs rs => sp.post (mkRegs xs) (mkRegs rs))
private theorem ptsTo_pair_u64 (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) : ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  simpa [ptsToU64, leBytes64_len] using @ptsTo_append p dq (leBytes64 a) (leBytes64 b) (by simp)
private theorem noCallVeneers {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {a : AtomSep.ObjLink.CodeAtom}
    (h : a.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true := by decide) : ctx ⊢ AtomVeneersLoaded a pl :=
  Entails.trans (by simpa [AtomSep.sepConj_emp] using sepConj_elim_right ctx emp) (atomVeneersLoaded_of_noCallRelocs h)
private theorem resolve0_atom {pl : LinkPlacement} (a : AtomId) : pl.resolveTarget (.atom a 0) 0 = pl.atomAddr a := by simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase]

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem abiCallOk_absorb_ctx_pers {entry : BitVec 64} {P : SepProp} {spec : AbiSpec} (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx { spec with pre := fun rb => P ∗ spec.pre rb }) : AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff] at hok ⊢; intro rb cap hsp hcap; refine AtomSep.Reaches.mono_pre ?_ (hok rb cap hsp hcap); dsimp only
  exact Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hP))) (by sep_perm)
private theorem extSound_abi {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym ccId nArgs nRets : Nat} {sp : AbiSpec}
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv) (hcc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hsn : sp.stackNeed ≤ stackOf sym) (hok : AbiCallOk onExit (ext.symAddr sym) ctx sp)
    (hPre : ∀ rb, sp.pre (mkRegs (aapcs64GprVals nArgs rb)) ⊢ sp.pre rb := by exact fun _ => Entails.refl _)
    (hPost : ∀ rb rb', sp.post rb rb' ⊢ sp.post (mkRegs (aapcs64GprVals nArgs rb)) (mkRegs (aapcs64GprVals nRets rb')) := by exact fun _ _ => Entails.refl _)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) : Arm64ExtSound onExit ctx (ext.withCall sym ccId (v4OfAbi ccId nArgs nRets sp)) stackOf .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr (hA := hA) (hR := hR) hExt hcc hsn hPre hPost hok
private theorem abiCallOk_of_v5_gpr {sym ccId nArgs nRets : Nat} {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sp : AbiSpec}
    (hL : Arm64ProgLinked onExit ctx P ext stackOf .sysv) (hcc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false)) (hsn : stackOf sym ≤ sp.stackNeed)
    (hbody : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ sp.pre (mkRegs xs)) ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId (xs.map (Val.int .w64)) (fun vs => Bridges.matchGprList nRets vs fun rs => sp.post (mkRegs xs) (mkRegs rs)))
    (hPre : ∀ rb, sp.pre rb ⊢ sp.pre (mkRegs (aapcs64GprVals nArgs rb)) := by exact fun _ => Entails.refl _)
    (hPost : ∀ rb rb', sp.post (mkRegs (aapcs64GprVals nArgs rb)) (mkRegs (aapcs64GprVals nRets rb')) ⊢ sp.post rb rb' := by exact fun _ _ => Entails.refl _)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) : AbiCallOk onExit (ext.symAddr sym) ctx sp :=
  abiCallOk_of_wpProgCall_gpr (tp := 0#64) (hA := hA) (hR := hR) hL hcc hsn (fun xs => sp.pre (mkRegs xs)) (fun xs rs => sp.post (mkRegs xs) (mkRegs rs)) hPre hPost hbody

/-! ## 1. Tier-1 Leaves: `StaticStrPayload::get`, `&str::type_id`, `String::type_id` -/

/-- Contract for `<StaticStrPayload as PanicPayload>::get(x0 = payPtr) -> (payPtr, &str Any vtable)`. -/
@[expose] def staticStrPayloadGetSpec (pl : LinkPlacement) (payPtr : BitVec 64) : AbiSpec where
  stackNeed := 0; pre := fun rb => ⌜rb.x0 = payPtr⌝
  post := fun _ rb' => ⌜rb'.x0 = payPtr ∧ rb'.x1 = pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id⌝
#derive_abi_frames staticStrPayloadGetSpec

-- `PhV5StaticStrGetDecomp` inferred `argLocs := [], retLocs := []` for pass-through `x0`; refine to `x0 → (x0, x1)`.
private def phStaticStrGetFixed_cc : CallConv Arm64Loc := aapcs64CallConv 1 2 0 0 false
private def phStaticStrGetFixed_ccTable : CallConvTable Arm64Loc := { lookup := fun | 0 => some phStaticStrGetFixed_cc | _ => none }
private def phStaticStrGetFixed_hints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := [], syms := GeneratedLean.VDec.PhV5StaticStrGetDecomp.phStaticStrGet_hints.syms,
    blocks := [{ off := 0, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [.x0], spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp phStaticStrGetFixed_cc, retState := .inReg, freeSlots := [], dead := false }] }
private def phStaticStrGetFixed_l1 : V4Fn := { cc := 0, entry := 0, allocas := [], blocks := [{ params := [.int .w64], ops := [Op.pure (.symAddr 0 0) []], term := Term.ret [1, 0] }] }

/-- ProofLib V5 Tier-1 verification of `<StaticStrPayload as PanicPayload>::get`. -/
theorem static_str_payload_get_atom_ok (payPtr : BitVec 64) (hcode : ctx ⊢ CodeAtomLoaded staticStrGetAtom pl) :
    AbiCallOk onExit (pl.atomAddr staticStrGetAtom.id) ctx (staticStrPayloadGetSpec pl payPtr) := by
  let vt := pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr onExit _ pl ctx phStaticStrGetFixed_ccTable phStaticStrGetFixed_cc phStaticStrGetFixed_hints phStaticStrGetFixed_l1
    (Arm64EnvCtx.empty (fun _ => vt) phStaticStrGetFixed_ccTable) rfl (fun _ h => h) hcode noCallVeneers (by decide +kernel) (by decide +kernel) (fun _ _ _ _ h => nomatch h)
    (hSyms := fun _ hm => by simp only [phStaticStrGetFixed_hints, GeneratedLean.VDec.PhV5StaticStrGetDecomp.phStaticStrGet_hints, List.mem_singleton] at hm; subst hm; exact (resolve0_atom _).symm)
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 1) (nRets := 2) (checkMem2Reg_empty phStaticStrGetFixed_l1) rfl (Nat.le_refl 0) hLower
    (fun xs => (staticStrPayloadGetSpec pl payPtr).pre (mkRegs xs)) (fun xs rs => (staticStrPayloadGetSpec pl payPtr).post (mkRegs xs) (mkRegs rs)) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs _ hl => by
      rcases xs with _ | ⟨x0, _ | _⟩ <;> try (simp at hl)
      refine AtomSep.pure_elim fun h => ?_; subst h
      exact bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 x0, .int .w64 vt]) (by v5_vcgen) (by simp [interpBufMem_arm64_nil]; sep_perm) (by simp [interpBufMem_arm64_nil]; exact AtomSep.pure_intro ⟨rfl, rfl⟩)

/-- Contract for `<T as core::any::Any>::type_id(x8 = outPtr)` writing 16-byte `TypeId` `(lo64, hi64)`. -/
@[expose] def anyTypeIdSpec (outPtr lo64 hi64 : BitVec 64) : AbiSpec where
  stackNeed := 0; pre := fun rb => ⌜rb.x8 = outPtr ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 16
  post := fun _ _ => ptsTo outPtr .full (leBytes64 lo64 ++ leBytes64 hi64)
#derive_abi_frames anyTypeIdSpec

private theorem any_type_id_v5_ok {atom : AtomSep.ObjLink.CodeAtom} {roAtom : ObjDataAtom} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (outPtr lo64 hi64 : BitVec 64) (hcc : cc.argLocs = [.x8]) (hro : ctx ⊢ RODataAtomLoaded roAtom pl)
    (hroBytes : roAtom.relocs = [] ∧ roAtom.bytes.length = roAtom.size ∧ 16 ≤ roAtom.size ∧ (roAtom.bytes.drop 0).take 16 = leBytes64 lo64 ++ leBytes64 hi64)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx (Arm64EnvCtx.empty (fun _ => pl.atomAddr roAtom.id)) cc 0 .sysv fn)
    (hReach : ∀ ab, outPtr.toNat + 16 ≤ 2 ^ 64 → BufReaches (promoteFn fn Mem2RegPlan.empty) (fun _ => pl.atomAddr roAtom.id) ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init (pl.atomAddr roAtom.id) .discarded (leBytes64 lo64 ++ leBytes64 hi64), .init outPtr .full (leBytes64 lo64 ++ leBytes64 hi64)])
      fn.entry [.int .w64 outPtr] (initRegs Mem2RegPlan.empty) [.init (pl.atomAddr roAtom.id) .discarded (leBytes64 lo64 ++ leBytes64 hi64), .uninit outPtr 16]) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (anyTypeIdSpec outPtr lo64 hi64) := by
  let roAddr := pl.atomAddr roAtom.id; let roBytes := leBytes64 lo64 ++ leBytes64 hi64
  have hRoPts : ctx ⊢ ptsTo roAddr .discarded roBytes := by
    have hex := AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := roAtom) (pl := pl) (off := 0) (len := 16) (by omega) hroBytes.1 hroBytes.2.1; rw [BitVec.add_zero, hroBytes.2.2.2] at hex; exact Entails.trans hro hex
  refine abiCallOk_absorb_ctx_pers hRoPts (abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty) (checkMem2Reg_empty fn) rfl (Nat.le_refl 0) hLower
    { cc := 0, pre := fun args => ⌜args = [.int .w64 outPtr] ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo roAddr .discarded roBytes ∗ ptsToUninit outPtr 16, post := fun _ _ => ptsTo outPtr .full roBytes }
    (fun rb => by dsimp only [anyTypeIdSpec, readCallConvArgs]; rw [hcc]; exact Entails.trans (Q := ⌜rb.x8 = outPtr ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun ⟨hx8, hbnd⟩ => pure_sepConj_intro_left ⟨by change [Val.int .w64 rb.x8] = _; rw [hx8], hbnd⟩ (Entails.refl _)))
    (fun _ _ => Entails.refl _) (fun args ab => pure_sepConj_elim_left fun ⟨hargs, hbnd⟩ => by
      subst hargs; exact bufWitness_intro (m₀ := [.init roAddr .discarded roBytes, .uninit outPtr 16]) (m₁ := [.init roAddr .discarded roBytes, .init outPtr .full roBytes])
        (F := emp) (rets := []) (hReach ab hbnd) (by simp [interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil]; sep_perm) (by simp [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_cancel)))

/-- ProofLib V5 Tier-1 verification of `<&str as core::any::Any>::type_id`. -/
theorem str_any_type_id_atom_ok (outPtr : BitVec 64) (hcode : ctx ⊢ CodeAtomLoaded strTypeIdAtom pl) (hro : ctx ⊢ RODataAtomLoaded cst16_off90Atom pl) :
    AbiCallOk onExit (pl.atomAddr strTypeIdAtom.id) ctx (anyTypeIdSpec outPtr 0xb9f602dc5fe9f65c#64 0x24c161f26c70c1f1#64) :=
  any_type_id_v5_ok outPtr _ _ rfl hro ⟨rfl, by decide, by decide, by decide⟩ (phStrTypeId_lowerSound onExit pl ctx _ hcode noCallVeneers fun _ hm => by simp only [phStrTypeId_hints, List.mem_singleton] at hm; subst hm; exact (resolve0_atom _).symm) (fun _ _ => by dsimp only [phStrTypeId_l2]; v5_vcgen; exact ⟨⟨_, rfl⟩, rfl⟩)

/-- ProofLib V5 Tier-1 verification of `<String as core::any::Any>::type_id`. -/
theorem string_any_type_id_atom_ok (outPtr : BitVec 64) (hcode : ctx ⊢ CodeAtomLoaded stringTypeIdAtom pl) (hro : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl) :
    AbiCallOk onExit (pl.atomAddr stringTypeIdAtom.id) ctx (anyTypeIdSpec outPtr 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64) :=
  any_type_id_v5_ok outPtr _ _ rfl hro ⟨rfl, by decide, by decide, by decide⟩ (phStringTypeId_lowerSound onExit pl ctx _ hcode noCallVeneers fun _ hm => by simp only [phStringTypeId_hints, List.mem_singleton] at hm; subst hm; exact (resolve0_atom _).symm) (fun _ _ => by dsimp only [phStringTypeId_l2]; v5_vcgen; exact ⟨⟨_, rfl⟩, rfl⟩)

/-! ## 2. Tier-0 (`MidProg`): `std::panicking::payload_as_str` -/

/-- Contract for `std::panicking::payload_as_str(x0 = dataPtr, x1 = anyVtable)` extracting `(strPtr, strLen)` at `fieldOff` (`0` for `&str`, `8` for `String`). -/
@[expose] def payloadAsStrSpec (dataPtr anyVtable strPtr strLen : BitVec 64) (dq : Dfrac) (fieldOff : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb => ⌜rb.x0 = dataPtr ∧ rb.x1 = anyVtable ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
  post := fun _ rb' => ⌜rb'.x0 = strPtr ∧ rb'.x1 = strLen⌝ ∗ ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
#derive_abi_frames payloadAsStrSpec

-- `PhV5PayloadAsStrDecomp` omitted `Arm64Loc.x8` (`sret`) from `indCalls` (`ccId = 1, 2`); patch and re-certify.
private def phPayloadAsStrFixed_cc1 : CallConv Arm64Loc := { argLocs := [.x8], retLocs := [], preservedLocs := Arm64Loc.aapcs64Preserved, argTys := [.int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false }
private def phPayloadAsStrFixed_cc2 : CallConv Arm64Loc := { phPayloadAsStrFixed_cc1 with argLocs := [.x0, .x8], argTys := [.int .w64, .int .w64] }
private def phPayloadAsStrFixed_ccTable : CallConvTable Arm64Loc := { lookup := fun | 0 => some phPayloadAsStr_cc | 1 => some phPayloadAsStrFixed_cc1 | 2 => some phPayloadAsStrFixed_cc2 | _ => none }
private def phPayloadAsStrFixed_l1 : V4Fn :=
  { phPayloadAsStr_l1 with blocks := phPayloadAsStr_l1.blocks.map fun b => { b with ops := b.ops.map fun | .callInd 3 1 [] => .callInd 3 1 [2] | .callInd 3 2 [0] => .callInd 3 2 [0, 2] | op => op } }
private def typeIdV4Spec (ccId : Nat) (lo64 hi64 : BitVec 64) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args => match args.getLast? with | some (.int .w64 p) => ⌜p.toNat + 16 ≤ 2 ^ 64⌝ ∗ |==> ptsToUninit p 16 | _ => ⌜False⌝
  post := fun args rets => match args.getLast?, rets with | some (.int .w64 p), [] => ptsTo p .full (leBytes64 lo64 ++ leBytes64 hi64) | _, _ => ⌜False⌝
private theorem typeId_fnSpecAt {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {ccId : Nat} {typeIdFn lo64 hi64 : BitVec 64}
    (hSig : callConvToCallSig? cc 0 .sysv = some sig) (hFl : sig.flavor = .sysv)
    (hLast : ∀ rb, (readCallConvArgs cc rb).getLast? = some (.int .w64 rb.x8)) (hRets : ∀ rb, readCallConvRets cc rb = [])
    (htypeId : ∀ outPtr, AbiCallOk onExit typeIdFn ctx (anyTypeIdSpec outPtr lo64 hi64)) :
    ctx ⊢ FnSpecAt onExit typeIdFn (V4CallSpec.toCallSpec sig (typeIdV4Spec ccId lo64 hi64)) := by
  refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk ?_; rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig, AbiCallOk.def_iff]
  intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec, typeIdV4Spec]; rw [hLast]; dsimp only
  refine AtomSep.Reaches.mono_pre (P' := ⌜rb.x8.toNat + 16 ≤ 2 ^ 64⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ |==> ptsToUninit rb.x8 16))
    (by sep_perm) (AtomSep.Reaches.pure_left fun hbnd => AtomSep.Reaches.bupd_left
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) (bupd_frame_l _ _))
      (AtomSep.Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hbnd⟩ (Entails.refl _)))))
        (fun _ => by simp only [V4CallSpec.toCallSpec, hFl, anyTypeIdSpec, hRets]; exact Entails.refl _) ((AbiCallOk.def_iff.mp (htypeId rb.x8)) rb cap hsp hcap)))

/-- ProofLib V5 Tier-0 verification of `std::panicking::payload_as_str`, parameterized over the vtable `type_id` entry. -/
theorem payload_as_str_atom_ok (dataPtr anyVtable typeIdFn strPtr strLen lo64 hi64 : BitVec 64) (dq : Dfrac) (fieldOff : Nat)
    (hcase : (lo64 = 0xb9f602dc5fe9f65c#64 ∧ hi64 = 0x24c161f26c70c1f1#64 ∧ fieldOff = 0) ∨ (lo64 = 0xa0e05221f587336a#64 ∧ hi64 = 0x59b7734c1ed48d49#64 ∧ fieldOff = 8))
    (hcode : ctx ⊢ CodeAtomLoaded payloadAsStrAtom pl) (hvtable : ctx ⊢ ptsToU64 (anyVtable + 24#64) .discarded typeIdFn)
    (htypeId : ∀ outPtr, AbiCallOk onExit typeIdFn ctx (anyTypeIdSpec outPtr lo64 hi64)) :
    AbiCallOk onExit (pl.atomAddr payloadAsStrAtom.id) ctx (payloadAsStrSpec dataPtr anyVtable strPtr strLen dq fieldOff) := by
  let symFn : SymId → BitVec 64 := fun | 0 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_360Atom.id | _ => pl.atomAddr payloadAsStrAtom.id
  let ext0 := ((Arm64EnvCtx.empty symFn phPayloadAsStrFixed_ccTable).withCallInd typeIdFn 1 (typeIdV4Spec 1 lo64 hi64)).withCallInd typeIdFn 2 (typeIdV4Spec 2 lo64 hi64)
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := phPayloadAsStrFixed_l1, cc := 0, abPred := FrameChunksAbLayout 48 phPayloadAsStr_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext0 (fun _ => 48) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty (arm64ExtSound_empty symFn phPayloadAsStrFixed_ccTable _)) rfl fun envCtx hS hI _ _ =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit _ pl ctx phPayloadAsStrFixed_ccTable phPayloadAsStr_cc phPayloadAsStr_hints phPayloadAsStrFixed_l1
        envCtx 0 (fun _ => 0) rfl (fun _ h => h) hcode noCallVeneers (by decide +kernel) phPayloadAsStr_no_tpidr (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
        (hIndCalls := fun desc _ _ _ hMem hLk hCall => by
          rw [hI] at hCall; have hD : desc.isTail = false ∧ desc.flavor = .sysv := by simp only [phPayloadAsStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
          rcases hCall with ⟨rfl, hcc, rfl⟩ | ⟨rfl, hcc, rfl⟩ | hF
          · rw [hcc] at hLk; cases hLk; rw [hD.2]; exact ⟨0, _, by simp [hD.1], rfl, typeId_fnSpecAt (cc := phPayloadAsStrFixed_cc2) rfl rfl (fun _ => rfl) (fun _ => rfl) htypeId⟩
          · rw [hcc] at hLk; cases hLk; rw [hD.2]; exact ⟨0, _, by simp [hD.1], rfl, typeId_fnSpecAt (cc := phPayloadAsStrFixed_cc1) rfl rfl (fun _ => rfl) (fun _ => rfl) htypeId⟩
          · exact False.elim hF)
        (hSyms := fun _ hMem => by simp only [phPayloadAsStr_hints, List.mem_singleton] at hMem; subst hMem; rw [hS]; exact (resolve0_atom _).symm)
        (hTailTop := Or.inr (Or.inr (fun _ h => nomatch h)))
  let sp := payloadAsStrSpec dataPtr anyVtable strPtr strLen dq fieldOff
  refine abiCallOk_absorb_ctx_pers hvtable (abiCallOk_of_v5_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 2)
    (sp := { sp with pre := fun rb => ptsToU64 (anyVtable + 24#64) .discarded typeIdFn ∗ sp.pre rb }) hLinked rfl (Nat.le_refl 48) fun xs hl => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hl)
      dsimp only [sp, payloadAsStrSpec, mkRegs]
      refine Entails.trans (sepConj_elim_right ctx _) (Entails.trans (Q := ⌜x0 = dataPtr ∧ x1 = anyVtable ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64⌝ ∗ ptsToU64 (anyVtable + 24#64) .discarded typeIdFn ∗ ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)) (by sep_perm) (pure_sepConj_elim_left fun ⟨hx0, hx1, _, _⟩ => ?_))
      subst hx0; subst hx1; prog_inline; intro ab _
      refine Entails.trans (Q := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToU64 (x1 + 24#64) .discarded typeIdFn ∗ ptsTo (x0 + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen) ∗ ptsToUninit (ab 0) 16)
        (by change (_ ∗ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp)) ⊢ _; sep_perm) (pure_sepConj_elim_left fun habBnd => ?_)
      let A := progArch arm64V4Arch .erased P ext0 { tlsBase := 0#64 } (fun o _ => onExit o)
      prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_callInd_void_erased (A := A) (tgt := typeIdFn) (spec := typeIdV4Spec 1 lo64 hi64)
        (F := ptsToU64 (x1 + 24#64) .discarded typeIdFn ∗ ptsTo (x0 + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)) (postBody := ptsTo (ab 0) .full (leBytes64 lo64 ++ leBytes64 hi64)) rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (by dsimp only [typeIdV4Spec, envGetList, envGet, List.map, List.getD, List.getLast?]; exact Entails.trans (Q := ptsToUninit (ab 0) 16 ∗ _) (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left habBnd (AtomSep.bupd_intro _)))) (Entails.refl _) (fun _ _ => AtomSep.pure_elim False.elim) ?_
      rw [ptsTo_pair_u64 (ab 0) .full lo64 hi64]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_pair_u64 x0 dq strPtr strLen]; prog_steps_block; prog_branch; prog_steps_block; prog_reclaim
        · dsimp only [Bridges.matchGprList, sp, payloadAsStrSpec, mkRegs]; exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_cancel)
      · prog_steps_block; prog_branch; prog_steps_block; rw [← ptsTo_pair_u64 (ab 0) .full 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64]
        refine ProofLib.V4.Tactics.wpOps_callInd_void_erased (A := A) (tgt := typeIdFn) (spec := typeIdV4Spec 2 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64)
          (F := ptsToU64 (x1 + 24#64) .discarded typeIdFn ∗ ptsTo (x0 + BitVec.ofNat 64 8) dq (leBytes64 strPtr ++ leBytes64 strLen)) (postBody := ptsTo (ab 0) .full (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64)) rfl (Or.inl ⟨rfl, rfl, rfl⟩)
          (by dsimp only [typeIdV4Spec, envGetList, envGet, List.map, List.getD, List.getLast?]; exact sepConj_mono_left _ (pure_sepConj_intro_left habBnd (by simpa using AtomSep.ptsTo_uninit_of_full (ab 0) (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64)))) (Entails.refl _) (fun _ _ => AtomSep.pure_elim False.elim) ?_
        rw [ptsTo_pair_u64 (ab 0) .full 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64, show ptsTo (x0 + BitVec.ofNat 64 8) dq (leBytes64 strPtr ++ leBytes64 strLen) = (ptsToU64 (x0 + 8#64) dq strPtr ∗ ptsToU64 (x0 + 16#64) dq strLen) by simpa [BitVec.add_assoc] using ptsTo_pair_u64 (x0 + 8#64) dq strPtr strLen]
        prog_steps_block; prog_branch; prog_steps_block; prog_reclaim
        · dsimp only [Bridges.matchGprList, sp, payloadAsStrSpec, mkRegs]; exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_cancel))

/-- `std::panicking::payload_as_str` specialized to `&'static str` (`lanon_..._567Atom` vtable). -/
theorem payload_as_str_static_atom_ok (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac) (hcode : ctx ⊢ CodeAtomLoaded payloadAsStrAtom pl)
    (hcodeTid : ctx ⊢ CodeAtomLoaded strTypeIdAtom pl) (hroCst : ctx ⊢ RODataAtomLoaded cst16_off90Atom pl) (hroVt : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl) :
    AbiCallOk onExit (pl.atomAddr payloadAsStrAtom.id) ctx (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) strPtr strLen dq 0) :=
  payload_as_str_atom_ok dataPtr _ _ strPtr strLen _ _ dq 0 (Or.inl ⟨rfl, rfl, rfl⟩) hcode
    (Entails.trans hroVt (by simpa [resolve0_atom] using AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl 24 (.atom strTypeIdAtom.id 0) 0)) (fun outPtr => str_any_type_id_atom_ok outPtr hcodeTid hroCst)

/-- `std::panicking::payload_as_str` specialized to `String` (`lanon_..._767Atom` vtable). -/
theorem payload_as_str_string_atom_ok (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac) (hcode : ctx ⊢ CodeAtomLoaded payloadAsStrAtom pl)
    (hcodeTid : ctx ⊢ CodeAtomLoaded stringTypeIdAtom pl) (hroCst : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl) (hroVt : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom pl) :
    AbiCallOk onExit (pl.atomAddr payloadAsStrAtom.id) ctx (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) strPtr strLen dq 8) :=
  payload_as_str_atom_ok dataPtr _ _ strPtr strLen _ _ dq 8 (Or.inr ⟨rfl, rfl, rfl⟩) hcode
    (Entails.trans hroVt (by simpa [resolve0_atom] using AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom pl 24 (.atom stringTypeIdAtom.id 0) 0)) (fun outPtr => string_any_type_id_atom_ok outPtr hcodeTid hroCst)

/-! ## 3. Tier-0 (`MidProg`): `<String as core::fmt::Write>::write_str` -/

/-- Postcondition bundle for a freshly-allocated `String` at `selfPtr` containing `bs`. -/
@[expose] def FreshStringWritten (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
    ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗
    ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra

/-- Contract for `<String as core::fmt::Write>::write_str` starting from `String::new()` `(0, 1#64, 0)`. -/
@[expose] def stringWriteStrFreshSpec (m : MallocngIface onExit pl) (selfPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb => let nc := VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 bs.length
    ⌜rb.x0 = selfPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      (0 < bs.length → nc ≤ MAX_MALLOC_REQ ∧ mallocPhysCost nc ≤ pa ∧ mallocSlotsCost nc ≤ sa)⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗ ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ ptsTo strPtr sdq bs ∗ m.Heap pa sa
  post := fun _ rb' => ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa
#derive_abi_frames stringWriteStrFreshSpec

private theorem freshStringWritten_intro {m : MallocngIface onExit pl} {selfPtr capVal ptrVal : BitVec 64} {bs : List (BitVec 8)} {pa sa pa' sa' : Nat} {extra : SepProp}
    (h : capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa) :
    (ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal ∗ ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra) ⊢ FreshStringWritten m selfPtr bs pa sa := by
  refine Entails.trans ?_ (sepExists_intro _ capVal); refine Entails.trans ?_ (sepExists_intro _ ptrVal); refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ extra); exact pure_sepConj_intro_left h (Entails.refl _)

/-- `<String as core::fmt::Write>::write_str` starting from `String::new()`, parameterized over `memcpy` and `RawVecInner::do_reserve_and_handle`. -/
theorem string_write_str_fresh_atom_ok (m : MallocngIface onExit pl) (selfPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stringWriteStrAtom pl) (hven : ctx ⊢ AtomVeneersLoaded stringWriteStrAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (VerifiedLibraries.MuslRust.memcpyUninitSpec sdq bs))
    (hreserve : AbiCallOk onExit (pl.atomAddr doReserveAtom.id) ctx (doReserveFreshSpec m.Heap m.Block selfPtr 1#64 1 1 pa sa m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stringWriteStrAtom.id) ctx (stringWriteStrFreshSpec m selfPtr strPtr sdq bs pa sa) := by
  let symAddr : SymId → BitVec 64 := fun | 0 => pl.symAddr "memcpy" | 1 => pl.atomAddr doReserveAtom.id | _ => pl.atomAddr stringWriteStrAtom.id
  let stackOf : SymId → Nat := fun | 0 => 0 | 1 => 112 + m.mallocStackNeed | _ => 160 + m.mallocStackNeed
  let resSp := doReserveFreshSpec m.Heap m.Block selfPtr 1#64 1 1 pa sa m.mallocStackNeed
  have hExt := extSound_abi (sym := 1) (ccId := 2) (nArgs := 5) (nRets := 0) (sp := resSp) (extSound_abi (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1) (sp := VerifiedLibraries.MuslRust.memcpyUninitSpec sdq bs) (arm64ExtSound_empty symAddr phStringWriteStr_ccTable stackOf) rfl (Nat.le_refl 0) hmemcpy) rfl (Nat.le_refl _) hreserve
  let P := MidProg.add MidProg.empty 2 { fn := phStringWriteStr_l2, cc := 0, abPred := FrameChunksAbLayout phStringWriteStr_hints.frameSize phStringWriteStr_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P _ stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv => by
      have hL := phStringWriteStr_lowerSoundWith onExit pl ctx envCtx (112 + m.mallocStackNeed) (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp only [phStringWriteStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [stackOf])
        (fun desc c sig sp hMem hLk hSig hCall => by
          simp only [phStringWriteStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl | rfl
          · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_zero]; exact hEnv 0 1 c sig sp hLk hSig hCall⟩
          · exact ⟨rfl, by rw [resolve0_atom]; exact hEnv 1 2 c sig sp hLk hSig hCall⟩)
      rwa [show phStringWriteStr_hints.frameSize + (112 + m.mallocStackNeed) = stackOf 2 by simp [phStringWriteStr_hints, stackOf]; omega] at hL
  refine abiCallOk_of_v5_gpr (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1) hLinked rfl (Nat.le_refl _) fun xs hlen => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> try (simp at hlen)
    dsimp only [stringWriteStrFreshSpec, mkRegs]; refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, hselfBnd, hstrBnd, hlenLt, hcost⟩ => ?_)
    subst hx0; subst hx1; subst hx2; prog_inline; intro ab _; prog_steps
    by_cases hZero : bs.length = 0
    · rw [show BitVec.ofNat 64 bs.length = 0#64 by rw [hZero]]; prog_branch; prog_steps; dsimp only [Bridges.matchGprList, stringWriteStrFreshSpec, mkRegs, Val.encodeLE, Val.as64]
      refine Entails.trans (by sep_perm) (sepConj_mono_right (ptsTo x1 sdq bs) (pure_sepConj_intro_left (by decide)
        (Entails.trans (by rw [List.eq_nil_of_length_eq_zero hZero, ptsTo_nil]; dsimp only [ptsToU64, List.length_nil]; sep_perm)
          (freshStringWritten_intro (capVal := 0#64) (ptrVal := 1#64) (pa' := pa) (sa' := sa) (extra := emp) ⟨by decide, by rw [hZero]; simp, Nat.le_refl _, Nat.le_refl _⟩))))
    · let nc := VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 bs.length
      have hToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEqCap : rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (BitVec.ofNat 64 bs.length).toNat) = nc := by rw [hToNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; exact congrFun (congrFun rawVecGrowCapGen_eq_u8 0) bs.length
      have ⟨hReq, hPhys, hSlots⟩ := hcost (Nat.pos_of_ne_zero hZero)
      prog_branch_true; prog_steps; prog_ext_call! => _
      · dsimp only [resSp, doReserveFreshSpec, mkRegs]; rw [hEqCap, Nat.one_mul]; exact ⟨rfl, by omega, rfl, rfl, Nat.le_refl 1, by omega, Nat.le_refl 1, hReq, hPhys, hSlots⟩
      · dsimp only [resSp, doReserveFreshSpec, mkRegs]; rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
        rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, hNewBnd⟩ => ?_; prog_steps
        have hGe : bs.length ≤ nc := by rw [show nc = rawVecGrowCapGen 1 0 bs.length from (congrFun (congrFun rawVecGrowCapGen_eq_u8 0) bs.length).symm]; exact rawVecGrowCapGen_ge_req 1 0 bs.length
        rw [hEqCap, Nat.one_mul] at hNewBnd ⊢; rw [show ptsToUninit newPtr nc = (ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nc - bs.length)) by rw [hToNat]; have h := @ptsToUninit_add newPtr bs.length (nc - bs.length) (by omega); rwa [Nat.add_sub_cancel' hGe] at h]
        prog_ext_call! => rMem; · dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec, mkRegs]; omega
        dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec, mkRegs]; prog_steps; dsimp only [Bridges.matchGprList, stringWriteStrFreshSpec, mkRegs, Val.encodeLE, Val.as64]
        refine Entails.trans (by sep_perm) (sepConj_mono_right (ptsTo x1 sdq bs) (pure_sepConj_intro_left (by decide) (Entails.trans (by dsimp only [ptsToU64]; sep_perm)
          (freshStringWritten_intro (capVal := BitVec.ofNat 64 nc) (ptrVal := newPtr) (pa' := pa - mallocPhysCost nc) (sa' := sa - mallocSlotsCost nc) (extra := ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nc - bs.length) ∗ m.Block newPtr nc)
            ⟨fun hff => by have h := congrArg BitVec.toNat hff; simp only [BitVec.toNat_ofNat, MAX_MALLOC_REQ] at h hReq; omega, by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩))))

/-! ## 4. Tier-0 (`MidProg`): `<FormatStringPayload as PanicPayload>::get` -/

/-- External callee contract for `core::fmt::write(selfPtr, vtablePtr, templatePtr, fmtArgsPtr)` into a fresh `String::new()`. -/
@[expose] def fmtWriteFreshStringSpec (m : MallocngIface onExit pl) (selfPtr vtablePtr templatePtr fmtArgsPtr : BitVec 64)
    (R_in R_out : SepProp) (bs : List (BitVec 8)) (pa sa fmtStackNeed : Nat) : AbiSpec where
  stackNeed := fmtStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = fmtArgsPtr ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗ ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ R_in ∗ m.Heap pa sa
  post := fun _ _ => R_out ∗ FreshStringWritten m selfPtr bs pa sa
#derive_abi_frames fmtWriteFreshStringSpec

/-- Contract for `<FormatStringPayload as PanicPayload>::get(x0 = payPtr)` materializing `cap = 0xffffffffffffffff#64` via `core::fmt::write`. -/
@[expose] def formatStringPayloadGetSpec (m : MallocngIface onExit pl) (payPtr closurePtr argsPtr templatePtr fmtArgsPtr : BitVec 64)
    (cdq adq : Dfrac) (R_in R_out : SepProp) (bs : List (BitVec 8)) (pa sa fmtStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + fmtStackNeed
  pre := fun rb => ⌜rb.x0 = payPtr ∧ payPtr.toNat % 8 = 0 ∧ payPtr.toNat + 32 ≤ 2 ^ 64 ∧ closurePtr.toNat % 8 = 0 ∧
      closurePtr.toNat + 8 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 payPtr .full 0xffffffffffffffff#64 ∗ ptsToUninit (payPtr + 8#64) 16 ∗ ptsToU64 (payPtr + 24#64) .full closurePtr ∗
    ptsToU64 closurePtr cdq argsPtr ∗ ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗ R_in ∗ m.Heap pa sa
  post := fun _ rb' => ⌜rb'.x0 = payPtr ∧ rb'.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id⌝ ∗
    ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
    ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗ R_out ∗
    ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
      ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗
      ptsToU64 payPtr .full capVal ∗ ptsTo (payPtr + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra
#derive_abi_frames formatStringPayloadGetSpec

private theorem freshStringWritten_eq_payPost (m : MallocngIface onExit pl) (p : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) :
    FreshStringWritten m p bs pa sa = ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
      ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗ ptsToU64 p .full capVal ∗
      ptsTo (p + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra := by
  simp only [FreshStringWritten, ptsTo_pair_u64, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide, AtomSep.sepConj_assoc]
omit [SepPersistent ctx] in
private theorem abiCallOk_of_forall_x0 {entry : BitVec 64} {P : BitVec 64 → Prop} {sn : Nat} {spec : BitVec 64 → AbiSpec}
    (hsn : ∀ x, (spec x).stackNeed = sn) (hEx : ∀ rb, (spec rb.x0).pre rb ⊢ ⌜P rb.x0⌝ ∗ (spec rb.x0).pre rb) (hok : ∀ x, P x → AbiCallOk onExit entry ctx (spec x)) :
    AbiCallOk onExit entry ctx { stackNeed := sn, pre := fun rb => (spec rb.x0).pre rb, post := fun rb rb' => (spec rb.x0).post rb rb' } := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only at hcap ⊢
  exact AtomSep.Reaches.mono_pre (P' := ⌜P rb.x0⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ (spec rb.x0).pre rb))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hEx rb)))) (by sep_perm))
    (AtomSep.Reaches.pure_left fun hP => (AbiCallOk.def_iff.mp (hok rb.x0 hP)) rb cap hsp (by rw [hsn]; exact hcap))
private theorem bupd_pay_uninit (p v : BitVec 64) {F Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (hk : ((ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) ∗ F) ⊢ Q) : ((ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 16) ∗ F) ⊢ Q := by
  have hU : (ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 16) ⊢ |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := by
    refine Entails.trans (sepConj_mono_left _ (ProofLib.Core.V5.ptsToU64_to_uninit p v)) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    rw [show ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) by simpa [BitVec.add_assoc] using @ptsToUninit_add (p + 8#64) 8 8 (by omega), @ptsToUninit_add p 8 8 (by omega)]; change (ptsToUninit p 8 ∗ _) ⊢ _; sep_perm
  exact Entails.trans (sepConj_mono_left _ hU) (Entails.trans (bupd_frame_r _ _) (Entails.trans (AtomSep.bupd_mono hk) (AtomSep.IPM.ElimBupd.elim_bupd (L := AtomSep.IPM.instIpmLogicAtomSep))))
private theorem freshStringWritten_elim_w128 {m : MallocngIface onExit pl} {selfPtr : BitVec 64} {bs : List (BitVec 8)} {pa sa : Nat} {F Q : SepProp}
    (hk : ∀ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp), capVal ≠ 0xffffffffffffffff#64 → ptrVal.toNat + bs.length ≤ 2 ^ 64 → pa' ≤ pa → sa' ≤ sa →
      (ptsTo selfPtr .full (leBytes128 (ptrVal ++ capVal)) ∗ ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra ∗ F) ⊢ Q) :
    (FreshStringWritten m selfPtr bs pa sa ∗ F) ⊢ Q := by
  dsimp only [FreshStringWritten]; simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun capVal => sepExists_elim fun ptrVal => sepExists_elim fun pa' => sepExists_elim fun sa' => sepExists_elim fun extra => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
  refine Entails.trans (Q := (ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal) ∗ (ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra ∗ F)) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (Entails.of_eq (show (ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal) = ptsTo selfPtr .full (leBytes128 (ptrVal ++ capVal)) by rw [leBytes128_append64, ptsTo_pair_u64])))
      (Entails.trans (by sep_perm) (hk capVal ptrVal pa' sa' extra h1 h2 h3 h4)))
private theorem midAlloca48_elim {ab : AllocaId → BitVec 64} {F Q : SepProp} (hAb : FrameChunksAbLayout phFmtStrPayloadGet_hints.frameSize phFmtStrPayloadGet_hints.chunks ab)
    (hk : (ab 0).toNat + 48 ≤ 2 ^ 64 → (ab 0 + 24#64).toNat % 8 = 0 → (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 →
      (F ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) ⊢ Q) :
    (F ∗ midAllocaRes arm64V4Arch.logic phFmtStrPayloadGet_l2.allocas ab) ⊢ Q := by
  have hAl : (ab 0 + 24#64).toNat % 8 = 0 := by rcases hAb with ⟨sp0, hsp0, rfl⟩; change ((sp0 + BitVec.ofInt 64 (-80)) + 24#64).toNat % 8 = 0; rw [BitVec.toNat_add, BitVec.toNat_add, show (BitVec.ofInt 64 (-80)).toNat = 2 ^ 64 - 80 by decide]; simp only [BitVec.toNat_ofNat]; omega
  change (F ∗ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ⊢ Q
  rw [show ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) by
    rw [show (48 : Nat) = 16 + 32 by rfl, @ptsToUninit_add (ab 0) 16 32 (by omega), show (32 : Nat) = 8 + 24 by rfl, @ptsToUninit_add (ab 0 + 16#64) 8 24 (by omega), show (24 : Nat) = 8 + 16 by rfl, @ptsToUninit_add ((ab 0 + 16#64) + 8#64) 8 16 (by omega), show (16 : Nat) = 8 + 8 by rfl, @ptsToUninit_add (((ab 0 + 16#64) + 8#64) + 8#64) 8 8 (by omega)]; simp only [BitVec.add_assoc]; rfl]
  exact Entails.trans (Q := ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hB => hk hB hAl (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))

/-- `<FormatStringPayload as PanicPayload>::get` parameterized over `core::fmt::write`. -/
theorem format_string_payload_get_atom_ok (m : MallocngIface onExit pl) (payPtr closurePtr argsPtr templatePtr fmtArgsPtr : BitVec 64)
    (cdq adq : Dfrac) (R_in R_out : SepProp) (bs : List (BitVec 8)) (pa sa fmtStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded fmtStrPayloadGetAtom pl) (hven : ctx ⊢ AtomVeneersLoaded fmtStrPayloadGetAtom pl)
    (hfmtWrite : ∀ selfPtr : BitVec 64, selfPtr.toNat % 8 = 0 → selfPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx (fmtWriteFreshStringSpec m selfPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id) templatePtr fmtArgsPtr R_in R_out bs pa sa fmtStackNeed)) :
    AbiCallOk onExit (pl.atomAddr fmtStrPayloadGetAtom.id) ctx (formatStringPayloadGetSpec m payPtr closurePtr argsPtr templatePtr fmtArgsPtr cdq adq R_in R_out bs pa sa fmtStackNeed) := by
  let vtWrite := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id
  let symAddr : SymId → BitVec 64 := fun | 0 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id | 1 => vtWrite | 2 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" | _ => pl.atomAddr fmtStrPayloadGetAtom.id
  let stackOf : SymId → Nat := fun | 2 => fmtStackNeed | _ => 80 + fmtStackNeed
  let fmtSp : AbiSpec := { stackNeed := fmtStackNeed, pre := fun rb => (fmtWriteFreshStringSpec m rb.x0 vtWrite templatePtr fmtArgsPtr R_in R_out bs pa sa fmtStackNeed).pre rb, post := fun rb rb' => (fmtWriteFreshStringSpec m rb.x0 vtWrite templatePtr fmtArgsPtr R_in R_out bs pa sa fmtStackNeed).post rb rb' }
  have hExt := extSound_abi (sym := 2) (ccId := 1) (nArgs := 4) (nRets := 0) (sp := fmtSp) (arm64ExtSound_empty symAddr phFmtStrPayloadGet_ccTable stackOf) rfl (Nat.le_refl _)
    (abiCallOk_of_forall_x0 (P := fun x => x.toNat % 8 = 0 ∧ x.toNat + 24 ≤ 2 ^ 64) (spec := fun x => fmtWriteFreshStringSpec m x vtWrite templatePtr fmtArgsPtr R_in R_out bs pa sa fmtStackNeed)
      (fun _ => rfl) (fun _ => pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩ (pure_sepConj_intro_left h (Entails.refl _))) (fun x ⟨h1, h2⟩ => hfmtWrite x h1 h2))
  let P := MidProg.add MidProg.empty 3 { fn := phFmtStrPayloadGet_l2, cc := 0, abPred := FrameChunksAbLayout phFmtStrPayloadGet_hints.frameSize phFmtStrPayloadGet_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P _ stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hEnv => by
      have hL := phFmtStrPayloadGet_lowerSoundWith onExit pl ctx envCtx fmtStackNeed (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp only [phFmtStrPayloadGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; simp [stackOf])
        (fun desc c sig sp hMem hLk hSig hCall => by simp only [phFmtStrPayloadGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl; exact ⟨rfl, by rw [LinkPlacement.resolveTarget_zero]; exact hEnv 2 1 c sig sp hLk hSig hCall⟩)
        (fun desc hMem => by simp only [phFmtStrPayloadGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rw [hSym]; rcases hMem with rfl | rfl <;> exact (resolve0_atom _).symm)
      rwa [show phFmtStrPayloadGet_hints.frameSize + fmtStackNeed = stackOf 3 by simp [phFmtStrPayloadGet_hints, stackOf]] at hL
  refine abiCallOk_of_v5_gpr (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 2) hLinked rfl (Nat.le_refl _) fun xs hlen => by
    rcases xs with _ | ⟨x0, _ | _⟩ <;> try (simp at hlen)
    dsimp only [formatStringPayloadGetSpec, mkRegs]; refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_)
    subst hx0; rw [ptsTo_pair_u64 argsPtr adq templatePtr fmtArgsPtr]; prog_inline; intro ab hAb
    refine midAlloca48_elim hAb fun _ hAb24_al hAb24_bnd => ?_; prog_steps; prog_branch_true; prog_steps
    refine Entails.trans (Q := (ptsToU64 x0 .full 0xffffffffffffffff#64 ∗ ptsToUninit (x0 + 8#64) 16) ∗ _) (by sep_perm) (bupd_pay_uninit x0 0xffffffffffffffff#64 ?_)
    have hAb24_16 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by bv_solve
    rw [show ab 0 + 32#64 = (ab 0 + 24#64) + 8#64 by bv_solve, ← hAb24_16]
    change _ ∗ ptsToU64 (ab 0 + 24#64 + 8#64) .full 1#64 ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 (ab 0 + 24#64 + 16#64) .full 0#64 ∗ _ ⊢ _
    prog_ext_call! => _
    dsimp only [fmtSp, fmtWriteFreshStringSpec, mkRegs]
    refine Entails.trans (Q := FreshStringWritten m (ab 0 + 24#64) bs pa sa ∗ _) (by sep_perm) (freshStringWritten_elim_w128 fun capVal ptrVal pa' sa' extra hCapNe hPtrBnd hPaLe hSaLe => ?_)
    rw [hAb24_16]; prog_steps; prog_reclaim
    · dsimp only [Bridges.matchGprList, formatStringPayloadGetSpec, mkRegs, Val.encodeLE, Val.as64, Val.as128]; rw [leBytes128_append64, ptsTo_pair_u64, ← freshStringWritten_eq_payPost]
      refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_; dsimp only [ptsToU64]; sep_cancel; exact Entails.trans (by sep_perm) (freshStringWritten_intro ⟨hCapNe, hPtrBnd, hPaLe, hSaLe⟩)

/-- Symbol-addressed wrapper for `<FormatStringPayload as PanicPayload>::get`. -/
theorem format_string_payload_get_sym_ok (m : MallocngIface onExit pl) (payPtr closurePtr argsPtr templatePtr fmtArgsPtr : BitVec 64)
    (cdq adq : Dfrac) (R_in R_out : SepProp) (bs : List (BitVec 8)) (pa sa fmtStackNeed : Nat)
    (hsym : pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get" = pl.atomAddr fmtStrPayloadGetAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded fmtStrPayloadGetAtom pl) (hven : ctx ⊢ AtomVeneersLoaded fmtStrPayloadGetAtom pl)
    (hfmtWrite : ∀ selfPtr : BitVec 64, selfPtr.toNat % 8 = 0 → selfPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx (fmtWriteFreshStringSpec m selfPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id) templatePtr fmtArgsPtr R_in R_out bs pa sa fmtStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get") ctx (formatStringPayloadGetSpec m payPtr closurePtr argsPtr templatePtr fmtArgsPtr cdq adq R_in R_out bs pa sa fmtStackNeed) := by
  rw [hsym]; exact format_string_payload_get_atom_ok m payPtr closurePtr argsPtr templatePtr fmtArgsPtr cdq adq R_in R_out bs pa sa fmtStackNeed hcode hven hfmtWrite

end LibsignalBinary.Proofs.Runtime.PanicHook.Payload
