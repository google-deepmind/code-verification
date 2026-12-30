/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.BytesPromotableCow
import LibsignalBinary.Proofs.Wire.BytesSharedMut
import ProofLib.Arm64.V5
import GeneratedLean.VDec.WireV5BytesFinishGrowDecomp
import GeneratedLean.VDec.WireV5BytesDoReserveDecomp
import GeneratedLean.VDec.WireV5BytesReserveInnerDecomp

/-!
# `BytesMut::reserve_inner` & `RawVecInner` Growth Proofs (`Wire.BytesReserve`)

Verifies `RawVecInner::finish_grow`, `RawVecInner::do_reserve_and_handle`, and all 4 operational
paths of `BytesMut::reserve_inner` via `ProofLib.Arm64.V5`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesReserve

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded emp
  ptsToUninit_add sepConj_mono_left pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt CallSig atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId CallConv CallConvId CallConvTable SymId V4Fn Val V4CallSpec)
open ProofLib.V4.L2 (raiseFn raiseFn_meta raiseFn_refines_term rodataCtxOk_nil rawTableConsistent_empty)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64AtomCalleeDesc Arm64EnvCtx AtomLiveVeneersLoaded
  FrameChunksAbLayout Arm64AbiLowerSoundTermNoTpidrWith
  arm64V4Arch aapcs64CallConv callConvToCallSig? checkArm64Atom fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Core.V5 (wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee aapcs64GprVals matchGprList arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr
  arm64NoTpidrWith_mono_stackNeed
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_double rawVecGrowCap_gt_old
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
  rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesMutReserveInnerSym ldadd8RelSym WireBytesPlacement WireBytesLoadedCtx
  BytesMutValOwn BytesMutSharedHeaderOwn
  bytesMutReserveInnerInlineReclaimSpec bytesMutReserveInnerInlineGrowSpec
  bytesMutReserveInnerArcUniqueReclaimSpec bytesMutReserveInnerArcSharedCowSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  bytesSharedHeader_to_uninit24 add_sub_cancel_off bv_add_ofNat_eq add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (bv_sub_ofNat_eq)
open LibsignalBinary.Proofs.Wire.BytesSharedMut (shared_plus32_mod8)
open GeneratedLean.VDec.WireV5BytesFinishGrowDecomp (
  bytesFinishGrow_ccTable bytesFinishGrow_hints bytesFinishGrow_l2 bytesFinishGrow_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesDoReserveDecomp (
  bytesDoReserve_ccTable bytesDoReserve_hints bytesDoReserve_l1
)
open GeneratedLean.VDec.WireV5BytesReserveInnerDecomp (
  bytesReserveInner_ccTable bytesReserveInner_hints bytesReserveInner_l1
)

/-! ## 1. Dead-Block V5 Certificates & Helpers -/

private def markHintsDead (dead : List Nat) (h : Arm64AtomHints) (clearSyms : Bool := false) : Arm64AtomHints :=
  { h with
    blocks := h.blocks.mapIdx fun i b => if dead.contains i then { b with dead := true } else b
    syms := if clearSyms then [] else h.syms }

private def markFnDead (dead : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b => if dead.contains i then { b with ops := [], term := .unreachable } else b }

private def doReserveDead : List Nat := [3, 4]
private def doReserve_hintsDead : Arm64AtomHints := markHintsDead doReserveDead bytesDoReserve_hints
private def doReserve_l1Dead : V4Fn := markFnDead doReserveDead bytesDoReserve_l1
private def doReserve_l2Dead : V4Fn := raiseFn .erased doReserve_l1Dead {}

private def reserveInnerDead : List Nat :=
  [7, 13, 33, 34, 43, 45, 47, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64]
private def reserveInner_hintsDead : Arm64AtomHints :=
  markHintsDead reserveInnerDead bytesReserveInner_hints (clearSyms := true)
private def reserveInner_l1Dead : V4Fn := markFnDead reserveInnerDead bytesReserveInner_l1
private def reserveInner_l2Dead : V4Fn := raiseFn .erased reserveInner_l1Dead {}

private theorem doReserve_chk :
    checkArm64Atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
      bytesDoReserve_ccTable doReserve_hintsDead doReserve_l1Dead = true := by
  decide +kernel

private theorem doReserve_noTls : fnUsesTlsBase doReserve_l1Dead = false := by
  decide +kernel

private theorem reserveInner_chk :
    checkArm64Atom rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
      bytesReserveInner_ccTable reserveInner_hintsDead reserveInner_l1Dead = true := by
  decide +kernel

private theorem reserveInner_noTls : fnUsesTlsBase reserveInner_l1Dead = false := by
  decide +kernel

private theorem liveVeneers_of_allowed {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement}
    (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then allowed.contains r.offset else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind ⟨b, hb, hnd, hlo, hhi⟩ => ?_
  have hr' := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hlive : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hlive, ↓reduceIte, List.contains_iff_mem] at hr'
  exact hnone r.offset hr'

private theorem doReserve_liveVen_chk :
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.relocs.all
      (fun r =>
        if r.kind == .call26 || r.kind == .jump26 then
          if doReserve_hintsDead.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
          then ([0x40] : List Nat).contains r.offset else true
        else true) = true := by
  decide +kernel

private theorem reserveInner_liveVen_chk :
    rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.relocs.all
      (fun r =>
        if r.kind == .call26 || r.kind == .jump26 then
          if reserveInner_hintsDead.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
          then ([0xbc, 0x15c, 0x16c, 0x19c, 0x1b8, 0x304] : List Nat).contains r.offset else true
        else true) = true := by
  decide +kernel

private def hintsExtraSymAddr (pl : LinkPlacement) (hints : Arm64AtomHints) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => 0#64

private theorem abiCallOk_of_midFn_ext_extra {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} {flavor : AtomSep.AbiFlavor}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          ((Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr) s)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack flavor abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk]
      decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hStackSelf : ∀ cs : List (Arm64ExtCallee onExit ctx ccTable flavor),
      sym ∉ cs.map (·.sym) → Arm64ExtCallee.stackOf sym entryStack cs sym = entryStack := by
    intro cs; induction cs with
    | nil => intro _; simp [Arm64ExtCallee.stackOf]
    | cons c cs ih =>
      intro h; simp only [List.map_cons, List.mem_cons, not_or] at h
      unfold Arm64ExtCallee.stackOf; simp only [List.foldr_cons, beq_iff_eq, h.1, ↓reduceIte]
      simpa [Arm64ExtCallee.stackOf] using ih h.2
  have hSymSelf : ∀ cs : List (Arm64ExtCallee onExit ctx ccTable flavor),
      sym ∉ cs.map (·.sym) → Arm64ExtCallee.symAddrOf sym entryAddr cs extraSymAddr sym = entryAddr := by
    intro cs; induction cs with
    | nil => intro _; simp [Arm64ExtCallee.symAddrOf]
    | cons c cs ih =>
      intro h; simp only [List.map_cons, List.mem_cons, not_or] at h
      unfold Arm64ExtCallee.symAddrOf; simp only [List.foldr_cons, beq_iff_eq, h.1, ↓reduceIte]
      simpa [Arm64ExtCallee.symAddrOf] using ih h.2
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStackSelf callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, hSymSelf callees hSelfNotIn] using hRes

private theorem drop_ctx_pure {ctx : SepProp} [SepPersistent ctx] {P : Prop} {R G : SepProp}
    (h : P → R ⊢ G) : (ctx ∗ (⌜P⌝ ∗ R)) ⊢ G :=
  Entails.trans (by sep_cancel) (AtomSep.pure_sepConj_elim_left h)

private theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {R G : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ G) : ((∃ₛ x, Φ x) ∗ R) ⊢ G := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem bv_and_msb_eq_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 9223372036854775808#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  by_cases h63 : i = 63
  · subst h63; rw [BitVec.getLsbD_and, getLsbD_63_false_of_lt h]; rfl
  · have : (9223372036854775808#64 : BitVec 64).getLsbD i = false := by
      simp only [BitVec.getLsbD, show (9223372036854775808#64 : BitVec 64).toNat = 2 ^ 63 from rfl,
        Nat.testBit_two_pow, decide_eq_false_iff_not]; omega
    rw [BitVec.getLsbD_and, this, Bool.and_false]; simp

private theorem bv_and_1_ne_zero {w : BitVec 64} (h : w.getLsbD 0 = true) :
    (w &&& 1#64 != 0#64) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro hz
  have h0 := congrArg (fun x => x.getLsbD 0) hz
  rw [BitVec.getLsbD_and, h] at h0; simp at h0

private theorem bv_and_1_eq_zero {w : BitVec 64} (h : w.getLsbD 0 = false) :
    (w &&& 1#64 != 0#64) = false := by
  simp only [bne_eq_false_iff_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  by_cases h0 : i = 0
  · subst h0; rw [BitVec.getLsbD_and, h]; simp
  · have : (1#64 : BitVec 64).getLsbD i = false := by
      simp only [BitVec.getLsbD, show (1#64 : BitVec 64).toNat = 2 ^ 0 from rfl,
        Nat.testBit_two_pow, decide_eq_false_iff_not]; omega
    rw [BitVec.getLsbD_and, this, Bool.and_false]; simp

private theorem bv_and_1_eq_zero_false {w : BitVec 64} (h : w.getLsbD 0 = true) :
    (w &&& 1#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro hz
  have h0 := congrArg (fun x => x.getLsbD 0) hz
  rw [BitVec.getLsbD_and, h] at h0; simp at h0

private theorem bv_ule_ofNat_true {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt hb, decide_eq_true_eq]; omega

private theorem bv_ult_ofNat_false {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), decide_eq_false_iff_not]; omega

private theorem bv_ult_ofNat_true {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt hb, decide_eq_true_eq]; omega

private theorem shared_plus32_and7 {sharedPtr : BitVec 64}
    (hshal : sharedPtr.toNat % 8 = 0) (hshbnd : sharedPtr.toNat + 40 ≤ 2 ^ 64) :
    (sharedPtr + 32#64 &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl]
  exact shared_plus32_mod8 hshal hshbnd

private theorem evalOvfPred_addU_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), decide_eq_false_iff_not]; omega

private theorem forget_u64_triple (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 :=
  bytesSharedHeader_to_uninit24 p w0 w1 w2

private theorem bv_max_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (Nat.max a b) := by
  have hlt : (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = true ↔ b < a := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]
  by_cases h : b < a
  · rw [hlt.mpr h]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)
  · have hf : (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = false := Bool.eq_false_iff.mpr (mt hlt.mp h)
    rw [hf]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem rawVecGrowCap_ult {oldCap reqCap : Nat} (hmax : rawVecGrowCap oldCap reqCap ≤ MAX_MALLOC_REQ) :
    let m1 := if (BitVec.ofNat 64 oldCap <<< 1).ult (BitVec.ofNat 64 reqCap) = true
      then BitVec.ofNat 64 reqCap else BitVec.ofNat 64 oldCap <<< 1
    (if (8#64 : BitVec 64).ult m1 = true then m1 else 8#64) = BitVec.ofNat 64 (rawVecGrowCap oldCap reqCap) := by
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req oldCap reqCap
  have hdbl_le := rawVecGrowCap_ge_double oldCap reqCap
  have hmax1 : Nat.max reqCap (2 * oldCap) ≤ MAX_MALLOC_REQ := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hshl : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; rw [hshl, bv_max_ult (by omega) (by omega)]
  change (if (BitVec.ofNat 64 8).ult (BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap))) = true
    then BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap)) else BitVec.ofNat 64 8) = _
  rw [bv_max_ult (by omega) (by omega)]; rfl

/-! ## 2. `finish_grow` & `do_reserve_and_handle` (`bytes` Realloc Specialization) -/

private def bytesFinishGrowReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = origPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧ 1 ≤ oldCap ∧ bs.length ≤ oldCap ∧
      oldCap ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo origPtr .full bs ∗
    ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block origPtr oldCap ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap) (slotsAvail - reallocSlotsCost newCap)

private theorem finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id) ctx
      (bytesFinishGrowReallocSpec heap block outPtr origPtr bs oldCap newCap physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom pl := by
    refine Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hpl.ven_finish_grow_realloc
    · exact hpl.ven_finish_grow_shim
    · exact hpl.ven_finish_grow_alloc
  let rSpec := rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed
  let fSpec := bytesFinishGrowReallocSpec heap block outPtr origPtr bs oldCap newCap physAvail slotsAvail reallocStackNeed
  let callees : List (Arm64ExtCallee onExit ctx bytesFinishGrow_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.symAddr rustReallocSym)
        (fun xs => match xs with
          | [a0, a1, a2, a3] => rSpec.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [a0, a1, a2, a3], [r0] => rSpec.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0 }
          | _, _ => ⌜False⌝)
        (fun rb => Entails.rfl) (fun rb rb' => Entails.rfl) hrealloc (by decide) ]
  refine abiCallOk_of_midFn_ext_extra (ccTable := bytesFinishGrow_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout bytesFinishGrow_hints.frameSize bytesFinishGrow_hints.chunks)
    (abiSpec := fSpec) 99 0 4 1 bytesFinishGrow_l2 callees
    (hintsExtraSymAddr pl bytesFinishGrow_hints) (32 + reallocStackNeed)
    (fun xs => match xs with
      | [a0, a1, a2, a3] => fSpec.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [a0, a1, a2, a3], [r0] => fSpec.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0 }
      | _, _ => ⌜False⌝)
    (fun rb => Entails.rfl) (fun rb rb' => Entails.rfl) ?_ ?_ (by decide) (Nat.le_refl _)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
  · intro envCtx _ _ _ hEnvCalls
    refine bytesFinishGrow_lowerSoundWith onExit pl ctx envCtx reallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 99 (32 + reallocStackNeed) callees d.sym)
      hcode hven
      (fun d hd => by
        simp only [bytesFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          dsimp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, rSpec, rdlReallocGrowSpec] <;> omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [bytesFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, hintsExtraSymAddr, bytesFinishGrow_hints, LinkPlacement.resolveTarget, rustReallocSym]⟩))
  · intro xs hLen
    match xs with
    | [x0, x1, x2, x3] =>
      dsimp only [fSpec, bytesFinishGrowReallocSpec]
      refine drop_ctx_pure fun ⟨hx0, hx1, hx2, hx3, hout24, horig_nz, hold1, hlen_le, hold_le, hnewMax, hphys, hslots⟩ => ?_
      subst x0 x1 x2 x3
      have hm_lt := max_malloc_req_lt_pow63
      have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      prog_inline; intro ab _
      prog_steps_block
      prog_branch_false
      prog_steps_block
      prog_branch_false
      prog_steps_block
      prog_ext_call! => newPtr
      · dsimp only; rw [hnew_toNat]
        exact ⟨rfl, horig_nz, by decide, by change 1 ≤ newCap; omega, hlen_le, hold_le, by omega, hnewMax, hphys, hslots⟩
      · dsimp only; rw [hnew_toNat, AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
        prog_steps_block
        prog_branch_true
        have hout_sp : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
          rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide),
              ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide),
              show outPtr + 8#64 + 8#64 = outPtr + 16#64 by bv_solve]
        rw [hout_sp]
        prog_steps_block
        dsimp only [matchGprList, fSpec, bytesFinishGrowReallocSpec]
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        exact pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ (by sep_perm)

private def bytesDoReserveReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let len := bs.length; let newCap := rawVecGrowCap cap (len + additional)
    ⌜rb.x0 = rvPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2 = BitVec.ofNat 64 additional ∧
      rvPtr.toNat + 16 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧ 1 ≤ cap ∧ len ≤ cap ∧ newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 rvPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rvPtr + 8#64) .full origPtr ∗
    ptsTo origPtr .full bs ∗ ptsToUninit (origPtr + BitVec.ofNat 64 len) (cap - len) ∗
    block origPtr cap ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let len := bs.length; let newCap := rawVecGrowCap cap (len + additional)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 rvPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (rvPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 len) (newCap - len) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund cap) (slotsAvail - reallocSlotsCost newCap)

private theorem do_reserve_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs cap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.id) ctx
      (bytesDoReserveReallocSpec heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom doReserve_hintsDead pl := by
    refine Entails.trans (by sep_cancel) (liveVeneers_of_allowed [0x40] doReserve_liveVen_chk fun off h => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_do_reserve_fg
  let newCap := rawVecGrowCap cap (bs.length + additional)
  let fgAddr := pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id
  let dSpec := bytesDoReserveReallocSpec heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed
  -- Universal over `outPtr` via `∃ₛ` in `preFn` so `ab 0` is instantiated by `prog_ext_call!`:
  let fgPre : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a0, a1, a2, a3] =>
      (bytesFinishGrowReallocSpec heap block a0 origPtr bs cap newCap physAvail slotsAvail reallocStackNeed).pre
        { x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
    | _ => ⌜False⌝
  let fgPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [a0, a1, a2, a3], [r0] =>
      (bytesFinishGrowReallocSpec heap block a0 origPtr bs cap newCap physAvail slotsAvail reallocStackNeed).post
        { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0 }
    | _, _ => ⌜False⌝
  have hfg : AbiCallOk onExit fgAddr ctx
      { stackNeed := 32 + reallocStackNeed
        pre := fun rb => (bytesFinishGrowReallocSpec heap block rb.x0 origPtr bs cap newCap physAvail slotsAvail reallocStackNeed).pre rb
        post := fun rb rb' => (bytesFinishGrowReallocSpec heap block rb.x0 origPtr bs cap newCap physAvail slotsAvail reallocStackNeed).post rb rb' } := by
    intro rb cap0 hsp hcap
    exact finish_grow_realloc_atom_ok heap block rb.x0 origPtr bs cap newCap physAvail slotsAvail reallocStackNeed hpl hctx hrealloc rb cap0 hsp hcap
  let callees : List (Arm64ExtCallee onExit ctx bytesDoReserve_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 fgAddr fgPre fgPost
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hfg (by decide) ]
  refine abiCallOk_of_midFn_ext_extra (ccTable := bytesDoReserve_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout doReserve_hintsDead.frameSize doReserve_hintsDead.chunks)
    (abiSpec := dSpec) 99 0 3 1 doReserve_l2Dead callees
    (hintsExtraSymAddr pl doReserve_hintsDead) (96 + reallocStackNeed)
    (fun xs => match xs with
      | [a0, a1, a2] => dSpec.pre { x0 := a0, x1 := a1, x2 := a2 }
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [a0, a1, a2], [r0] => dSpec.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 }
      | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ ?_ (by decide) (Nat.le_refl _)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
  · intro envCtx _ _ _ hEnvCalls
    have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
      pl ctx bytesDoReserve_ccTable (aapcs64CallConv 3 1 0 0 false) doReserve_hintsDead doReserve_l1Dead envCtx
      (32 + reallocStackNeed) (fun d => Arm64ExtCallee.stackOf 99 (96 + reallocStackNeed) callees d.sym)
      (by decide) (fun _ hl => hl) doReserve_noTls hcode hven doReserve_chk
      (fun d hd => by
        simp only [doReserve_hintsDead, markHintsDead, bytesDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          dsimp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk] <;> omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [doReserve_hintsDead, markHintsDead, bytesDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [callees, fgAddr, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, hintsExtraSymAddr, doReserve_hintsDead, markHintsDead, bytesDoReserve_hints, LinkPlacement.resolveTarget]; try rfl⟩))
    have hL2 := hL1.of_refines (fnHi := doReserve_l2Dead)
      (raiseFn_meta .erased doReserve_l1Dead {}).2.2 (by sep_cancel)
      (raiseFn_refines_term arm64V4Arch .erased emp (ProofLib.V4.pers_emp_persistent _) doReserve_l1Dead {} (rodataCtxOk_nil _ _) (rawTableConsistent_empty _))
    exact arm64NoTpidrWith_mono_stackNeed (by dsimp [doReserve_hintsDead, markHintsDead, bytesDoReserve_hints]; omega) hL2
  · intro xs hLen
    match xs with
    | [x0, x1, x2] =>
      dsimp only [dSpec, bytesDoReserveReallocSpec]
      refine drop_ctx_pure fun ⟨hx0, hx1, hx2, hrv16, horig_nz, hcap1, hlen_le, hnewMax, hphys, hslots⟩ => ?_
      subst x0 x1 x2
      have hm_lt := max_malloc_req_lt_pow63
      have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
      have hgt_old := rawVecGrowCap_gt_old cap (bs.length + additional)
      prog_inline; intro ab _
      have halloc_eq : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep doReserve_l2Dead.allocas ab =
          (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) := by
        rw [show doReserve_l2Dead.allocas = [{ size := 32, align := 16 }] from (raiseFn_meta .erased doReserve_l1Dead {}).2.2]
        change ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 32, align := 16 }] ab = _
        rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton, AtomSep.sepConj_emp,
            ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
      rw [halloc_eq]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
        (AtomSep.pure_sepConj_elim_left fun hab32 => ?_)
      prog_steps_block
      rw [evalOvfPred_addU_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv_add_ofNat_eq additional bs.length, Nat.add_comm additional bs.length, rawVecGrowCap_ult hnewMax]
      prog_ext_call! => _rvFg
      · dsimp only [fgPre, bytesFinishGrowReallocSpec]
        refine ⟨rfl, rfl, rfl, rfl, ?_, horig_nz, hcap1, hlen_le, by omega, hnewMax, hphys, hslots⟩
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · refine sepExists_sepConj_elim_left fun newPtr => ?_
        rw [AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
        prog_steps_block
        have hadd16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_solve
        have hadd24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by bv_solve
        rw [hadd16, hadd24]
        prog_steps_block
        -- Reclaim ab 0 (8 uninit + 24 u64 triple → 32 uninit):
        have hfg_uninit : (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full newPtr ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional)))) ⊢
            |==> ptsToUninit (ab 0 + 8#64) 24 := by
          rw [← hadd16, ← hadd24]
          exact forget_u64_triple (ab 0 + 8#64) 0#64 newPtr (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional)))
        refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ hfg_uninit)
          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
        dsimp only [matchGprList, dSpec, bytesDoReserveReallocSpec]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (sepExists_intro _ newPtr))
        exact Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hab32 Entails.rfl) |>.trans
            (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl)))

/-! ## 3. `BytesMut::reserve_inner` (All 4 Operational Paths) -/

private theorem reserve_inner_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mcs : Nat) (callees : List (Arm64ExtCallee onExit ctx bytesReserveInner_ccTable .sysv))
    (spec : AbiSpec) (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hStack : 96 + mcs ≤ spec.stackNeed)
    (hNodup : (callees.map (·.sym)).Nodup)
    (hSelfNotIn : (99 : SymId) ∉ callees.map (·.sym))
    (hCalleeStack : ∀ d ∈ reserveInner_hintsDead.callees,
      Arm64ExtCallee.stackOf 99 (96 + mcs) callees d.sym ≤ mcs)
    (hCalleeTarget : ∀ d ∈ reserveInner_hintsDead.callees,
      d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend =
        Arm64ExtCallee.symAddrOf 99 (pl.atomAddr rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id)
          callees (hintsExtraSymAddr pl reserveInner_hintsDead) d.sym)
    (hBody : ∀ x0 x1 x2 : BitVec 64,
      (ctx ∗ spec.pre { x0 := x0, x1 := x1, x2 := x2 }) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf 99 0 reserveInner_l2Dead
            (FrameChunksAbLayout reserveInner_hintsDead.frameSize reserveInner_hintsDead.chunks))
          (Arm64ExtCallee.envCtxOf 99
            (pl.atomAddr rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id)
            callees (hintsExtraSymAddr pl reserveInner_hintsDead))
          { tlsBase := 0#64 } (fun o _ => onExit o) 99 0
          [.int .w64 x0, .int .w64 x1, .int .w64 x2]
          (fun rets => matchGprList 1 rets fun rs =>
            match rs with
            | [r0] => spec.post { x0 := x0, x1 := x1, x2 := x2 } { x0 := r0 }
            | _ => ⌜False⌝))
    (hPre : ∀ rb : MachineRegs, spec.pre rb ⊢ spec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } := by exact fun _ => Entails.rfl)
    (hPost : ∀ rb rb' : MachineRegs,
      spec.post { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } { x0 := rb'.x0 } ⊢ spec.post rb rb' := by exact fun _ _ => Entails.rfl) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx spec := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
      reserveInner_hintsDead pl := by
    refine Entails.trans (by sep_cancel)
      (liveVeneers_of_allowed [0xbc, 0x15c, 0x16c, 0x19c, 0x1b8, 0x304] reserveInner_liveVen_chk fun off h => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_reserve_inner_memcpy_inline
    · exact hpl.ven_reserve_inner_shim
    · exact hpl.ven_reserve_inner_alloc
    · exact hpl.ven_reserve_inner_memcpy_cow
    · exact hpl.ven_reserve_inner_ldadd
    · exact hpl.ven_reserve_inner_do_reserve_inline
  refine abiCallOk_of_midFn_ext_extra (ccTable := bytesReserveInner_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout reserveInner_hintsDead.frameSize reserveInner_hintsDead.chunks)
    (abiSpec := spec) 99 0 3 1 reserveInner_l2Dead callees
    (hintsExtraSymAddr pl reserveInner_hintsDead) (96 + mcs)
    (fun xs => match xs with
      | [a0, a1, a2] => spec.pre { x0 := a0, x1 := a1, x2 := a2 }
      | _ => ⌜False⌝)
    (fun xs rs => match xs with
      | [a0, a1, a2] =>
        match rs with
        | [r0] => spec.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 }
        | _ => ⌜False⌝
      | _ => ⌜False⌝)
    hPre hPost ?_ ?_ (by decide) hStack hNodup hSelfNotIn
  · intro envCtx _ _ _ hEnvCalls
    have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
      pl ctx bytesReserveInner_ccTable (aapcs64CallConv 3 1 0 0 false)
      reserveInner_hintsDead reserveInner_l1Dead envCtx mcs
      (fun d => Arm64ExtCallee.stackOf 99 (96 + mcs) callees d.sym)
      (by decide) (fun _ hl => hl) reserveInner_noTls hcode hven reserveInner_chk
      hCalleeStack (Arm64ExtCallee.lowerCallsBridge hEnvCalls hCalleeTarget)
    have hL2 := hL1.of_refines (fnHi := reserveInner_l2Dead)
      (raiseFn_meta .erased reserveInner_l1Dead {}).2.2 (by sep_cancel)
      (raiseFn_refines_term arm64V4Arch .erased emp (ProofLib.V4.pers_emp_persistent _)
        reserveInner_l1Dead {} (rodataCtxOk_nil _ _) (rawTableConsistent_empty _))
    exact arm64NoTpidrWith_mono_stackNeed
      (by dsimp [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints]; omega) hL2
  · intro xs hLen
    match xs with
    | [x0, x1, x2] => simpa using hBody x0 x1 x2

theorem reserve_inner_inline_reclaim_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr origPtr ptr data : BitVec 64) (bs : List (BitVec 8)) (off cap additional : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full bs)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineReclaimSpec selfPtr origPtr ptr data bs off cap additional) := by
  let mSpec := memcpyUninitSpec .full bs
  let callees : List (Arm64ExtCallee onExit ctx bytesReserveInner_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1 (pl.symAddr "memcpy")
        (fun xs => match xs with
          | [a0, a1, a2] => mSpec.pre { x0 := a0, x1 := a1, x2 := a2 }
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [a0, a1, a2], [r0] => mSpec.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 }
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy (by decide) ]
  refine reserve_inner_v5 0 callees _ hpl hctx
    (by dsimp [bytesMutReserveInnerInlineReclaimSpec]; omega)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, mSpec, memcpyUninitSpec] <;> omega)
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
          hintsExtraSymAddr, reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
          LinkPlacement.resolveTarget]⟩)
    fun x0 x1 x2 => ?_
  dsimp only [bytesMutReserveInnerInlineReclaimSpec, BytesMutValOwn]
  refine drop_ctx_pure fun ⟨hx0, hx1, hself32, hbit0, hshr5, hptr, hlen_off, hlen_cap, hadd_le, horig_bnd, hcap_off64⟩ => ?_
  subst x0 x1 hptr
  have hlen_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_inline; intro ab _
  prog_steps_block
  rw [bv_and_1_ne_zero hbit0]; simp only [↓reduceIte]
  prog_steps_block
  rw [bv_ult_ofNat_false hlen_cap (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_sub_ofNat_eq hlen_cap (by omega), hshr5]
  rw [evalOvfPred_addU_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_add_ofNat_eq (cap - bs.length) off, bv_ult_ofNat_false hlen_off (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_ult_ofNat_false hadd_le (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [show origPtr + BitVec.ofNat 64 off - BitVec.ofNat 64 off = origPtr by bv_solve]
  rw [show ptsToUninit origPtr bs.length = ptsToUninit origPtr (BitVec.ofNat 64 bs.length).toNat by rw [hlen_tn]]
  prog_ext_call! => _rvC
  · dsimp only [mSpec, memcpyUninitSpec]; rw [hlen_tn]
    refine ⟨rfl, by omega, ?_⟩
    by_cases h0 : bs.length = 0
    · have := (origPtr + BitVec.ofNat 64 off).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · prog_steps_block
    rw [evalOvfPred_addU_false hcap_off64]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv_add_ofNat_eq cap off]
    prog_steps_block
    simp only [Val.encodeLE]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    dsimp only [matchGprList, bytesMutReserveInnerInlineReclaimSpec, BytesMutValOwn]
    exact Entails.trans (by sep_cancel) (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))

theorem reserve_inner_inline_grow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr origPtr data : BitVec 64) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block origPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs cap additional physAvail slotsAvail reallocStackNeed) := by
  let drAddr := pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.id
  let drPre : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a0, a1, a2] =>
      (bytesDoReserveReallocSpec heap block a0 origPtr bs cap additional physAvail slotsAvail reallocStackNeed).pre
        { x0 := a0, x1 := a1, x2 := a2 }
    | _ => ⌜False⌝
  let drPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [a0, a1, a2], [r0] =>
      (bytesDoReserveReallocSpec heap block a0 origPtr bs cap additional physAvail slotsAvail reallocStackNeed).post
        { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 }
    | _, _ => ⌜False⌝
  have hdr : AbiCallOk onExit drAddr ctx
      { stackNeed := 96 + reallocStackNeed
        pre := fun rb => (bytesDoReserveReallocSpec heap block rb.x0 origPtr bs cap additional physAvail slotsAvail reallocStackNeed).pre rb
        post := fun rb rb' => (bytesDoReserveReallocSpec heap block rb.x0 origPtr bs cap additional physAvail slotsAvail reallocStackNeed).post rb rb' } := by
    intro rb cap0 hsp hcap
    exact do_reserve_realloc_atom_ok heap block rb.x0 origPtr bs cap additional physAvail slotsAvail reallocStackNeed hpl hctx (hrealloc cap) rb cap0 hsp hcap
  let callees : List (Arm64ExtCallee onExit ctx bytesReserveInner_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 9 1 3 1 drAddr drPre drPost
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdr (by decide) ]
  refine reserve_inner_v5 (112 + reallocStackNeed) callees _ hpl hctx
    (by dsimp [bytesMutReserveInnerInlineGrowSpec]; omega)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk] <;> omega)
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [callees, drAddr, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
          hintsExtraSymAddr, reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
          LinkPlacement.resolveTarget]; try rfl⟩)
    fun x0 x1 x2 => ?_
  dsimp only [bytesMutReserveInnerInlineGrowSpec, BytesMutValOwn]
  refine drop_ctx_pure fun ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshr5, horig_nz, hcap1, hlen_cap, hneed, hnewMax, hphys, hslots⟩ => ?_
  subst x0 x1
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
  prog_inline; intro ab _
  have halloc_eq : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep reserveInner_l2Dead.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) := by
    rw [show reserveInner_l2Dead.allocas = [{ size := 32, align := 16 }] from (raiseFn_meta .erased reserveInner_l1Dead {}).2.2]
    change ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 32, align := 16 }] ab = _
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton, AtomSep.sepConj_emp]
  rw [halloc_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (AtomSep.pure_sepConj_elim_left fun hab32 => ?_)
  prog_steps_block
  rw [bv_and_1_ne_zero hbit0]; simp only [↓reduceIte]
  prog_steps_block
  rw [bv_ult_ofNat_false hlen_cap (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_sub_ofNat_eq hlen_cap (by omega), hshr5, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      evalOvfPred_addU_false (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hB14 : ∀ v8 : Val,
      (ptsToU64 selfPtr .full origPtr ∗ ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 24#64) .full data ∗
        ptsTo origPtr .full bs ∗ ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block origPtr cap ∗ heap physAvail slotsAvail ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased
          (Arm64ExtCallee.progOf 99 0 reserveInner_l2Dead
            (FrameChunksAbLayout reserveInner_hintsDead.frameSize reserveInner_hintsDead.chunks))
          (Arm64ExtCallee.envCtxOf 99
            (pl.atomAddr rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id)
            callees (hintsExtraSymAddr pl reserveInner_hintsDead))
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        (Arm64ExtCallee.envCtxOf 99
          (pl.atomAddr rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id)
          callees (hintsExtraSymAddr pl reserveInner_hintsDead))
        { tlsBase := 0#64 } reserveInner_l2Dead ab
        (fun rets => |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] => (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs
                cap additional physAvail slotsAvail reallocStackNeed).post
                { x0 := selfPtr, x1 := BitVec.ofNat 64 additional, x2 := x2 } { x0 := r0 }
            | _ => ⌜False⌝))
        (fun rets => |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] => (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs
                cap additional physAvail slotsAvail reallocStackNeed).post
                { x0 := selfPtr, x1 := BitVec.ofNat 64 additional, x2 := x2 } { x0 := r0 }
            | _ => ⌜False⌝))
        (fun o _ => onExit o) 14
        [.int .w64 (BitVec.ofNat 64 additional), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)), .int .w64 selfPtr,
         .int .w64 data, .int .w64 (BitVec.ofNat 64 (cap - bs.length)),
         .int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64, v8] := by
    intro v8
    prog_steps_block
    have halloc_b0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)).getLsbD 0 = true := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and, halloc_flag]
    rw [bv_and_1_eq_zero_false halloc_b0]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, evalOvfPred_addU_false (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, evalOvfPred_addU_false (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv_ult_ofNat_true hneed (by omega)]; simp only [↓reduceIte]
    simp only [Val.encodeLE, show (BitVec.ofNat 64 (8 + 8) : BitVec 64) = 16#64 from rfl,
      show ab 0 + 16#64 = ab 0 + 8#64 + 8#64 by bv_solve,
      show (32 - (24 + 8) : Nat) = 0 from rfl, AtomSep.ptsToUninit_zero]
    prog_steps_block
    prog_ext_call! => _rvDr
    · dsimp only [drPre, bytesDoReserveReallocSpec]
      refine ⟨rfl, rfl, rfl, ?_, horig_nz, hcap1, hlen_cap, hnewMax, hphys, hslots⟩
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    · refine sepExists_sepConj_elim_left fun newPtr => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
      have hadd16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_solve
      rw [hadd16]
      prog_steps_block
      simp only [BitVec.ule, BitVec.toNat_zero, Nat.zero_le, decide_true, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      simp only [Val.encodeLE, Val.as64, AtomSep.emp_sepConj]
      let newCap := rawVecGrowCap cap (bs.length + additional)
      have hreclaim : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (ab 0 + 16#64) .full newPtr ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
          |==> ptsToUninit (ab 0 + 8#64) 24 := by
        rw [← hadd16, show ab 0 + 24#64 = ab 0 + 8#64 + 16#64 by bv_solve]
        exact forget_u64_triple (ab 0 + 8#64) (BitVec.ofNat 64 newCap) newPtr (BitVec.ofNat 64 bs.length)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (ab 0 + 16#64) .full newPtr ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
          (ptsTo (selfPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗
           ptsTo selfPtr .full (leBytes64 newPtr) ∗
           ptsTo newPtr .full bs ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
           block newPtr newCap ∗
           heap (physAvail - reallocPhysCost newCap + freePhysRefund cap) (slotsAvail - reallocSlotsCost newCap) ∗
           ptsToUninit (ab 0) 8 ∗
           ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (selfPtr + 24#64) .full data ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝))
        (Entails.trans (AtomSep.sepConj_mono_left _ hreclaim)
          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
      dsimp only [matchGprList, bytesMutReserveInnerInlineGrowSpec, BytesMutValOwn]
      rw [(Nat.sub_add_comm hphys).symm]
      refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (sepExists_intro _ newPtr))
      exact Entails.trans (by sep_perm)
        (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hab32 Entails.rfl) |>.trans
          (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl)))
  by_cases hlen0 : (0#64).ult (BitVec.ofNat 64 bs.length) = true
  · simp only [hlen0, ↓reduceIte]; exact hB14 _
  · simp only [hlen0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [BitVec.add_zero, bv_ult_ofNat_true hneed (by omega)]; simp only [↓reduceIte]
    exact hB14 _

theorem reserve_inner_arc_unique_reclaim_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr sharedPtr vecPtr ptr vecLen origRepr : BitVec 64) (off len cap additional vecCap : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcUniqueReclaimSpec selfPtr sharedPtr vecPtr ptr vecLen origRepr off len cap additional vecCap) := by
  refine reserve_inner_v5 0 [] _ hpl hctx
    (by dsimp [bytesMutReserveInnerArcUniqueReclaimSpec]; omega)
    (by simp) (by simp)
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [Arm64ExtCallee.stackOf] <;> omega)
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf,
          hintsExtraSymAddr, reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
          LinkPlacement.resolveTarget]⟩)
    fun x0 x1 x2 => ?_
  dsimp only [bytesMutReserveInnerArcUniqueReclaimSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  refine drop_ctx_pure fun ⟨hx0, hx1, hself32, hbit0, hshal, hshbnd, hptr, hfit, hvec_bnd, hcap64⟩ => ?_
  subst x0 x1 hptr
  prog_inline; intro ab _
  prog_steps_block
  rw [bv_and_1_eq_zero hbit0]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [evalOvfPred_addU_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; repeat prog_pure
  rw [shared_plus32_and7 hshal hshbnd]
  prog_steps_block
  prog_steps_block
  rw [bv_add_ofNat_eq len additional, add_sub_cancel_off vecPtr off]
  rw [evalOvfPred_addU_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_add_ofNat_eq off (len + additional)]
  rw [bv_ule_ofNat_true (by omega) hcap64]; simp only [↓reduceIte]
  prog_steps_block
  prog_steps_block
  simp only [Val.encodeLE, Val.as64]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  dsimp only [matchGprList, bytesMutReserveInnerArcUniqueReclaimSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))

private def ldaddCleanSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (refCnt : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x1.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 rb.x1 .full refCnt
  post := fun rb rb' => ⌜rb'.x0 = refCnt⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 rb.x1 .full (refCnt + rb.x0)

theorem reserve_inner_arc_shared_cow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcSharedCowSpec heap block lseAddr dqLse lseFlag
        selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt dqSrc bs cap additional physAvail slotsAvail allocStackNeed) := by
  have hldadd_clean : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (ldaddCleanSpec lseAddr dqLse lseFlag refCnt) :=
    AbiCallOk.conseq (spec := aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ => AtomSep.pure_sepConj_elim_left fun ⟨h0, _⟩ => pure_sepConj_intro_left h0 Entails.rfl) hldadd
  let aSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let mSpec := memcpyUninitSpec dqSrc bs
  let lSpec := ldaddCleanSpec lseAddr dqLse lseFlag refCnt
  let callees : List (Arm64ExtCallee onExit ctx bytesReserveInner_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1 (pl.symAddr "memcpy")
        (fun xs => match xs with | [a0, a1, a2] => mSpec.pre { x0 := a0, x1 := a1, x2 := a2 } | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with | [a0, a1, a2], [r0] => mSpec.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 } | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy (by decide),
      Arm64ExtCallee.ofAbiCallOk 3 3 0 0 (pl.symAddr rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim (by decide),
      Arm64ExtCallee.ofAbiCallOk 4 4 2 1 (pl.symAddr rustAllocSym)
        (fun xs => match xs with | [a0, a1] => aSpec.pre { x0 := a0, x1 := a1 } | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with | [a0, a1], [r0] => aSpec.post { x0 := a0, x1 := a1 } { x0 := r0 } | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc (by decide),
      Arm64ExtCallee.ofAbiCallOk 5 4 2 1 (pl.symAddr ldadd8RelSym)
        (fun xs => match xs with | [a0, a1] => lSpec.pre { x0 := a0, x1 := a1 } | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with | [a0, a1], [r0] => lSpec.post { x0 := a0, x1 := a1 } { x0 := r0 } | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hldadd_clean (by decide) ]
  refine reserve_inner_v5 allocStackNeed callees _ hpl hctx
    (by dsimp [bytesMutReserveInnerArcSharedCowSpec]; omega)
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, aSpec, mSpec, lSpec,
          rdlAllocSpec, memcpyUninitSpec, ldaddCleanSpec, rustNoAllocShimSpec] <;> omega)
    (fun d hd => by
      simp only [reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
          hintsExtraSymAddr, reserveInner_hintsDead, markHintsDead, bytesReserveInner_hints,
          LinkPlacement.resolveTarget, rustNoAllocShimSym, rustAllocSym, ldadd8RelSym]⟩)
    fun x0 x1 x2 => ?_
  dsimp only [bytesMutReserveInnerArcSharedCowSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  refine drop_ctx_pure fun ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshal, hshbnd, hrc_ne, hlen1, hnewMax, hsrc, hcap64, hphys, hslots⟩ => ?_
  subst x0 x1
  have hm_lt := max_malloc_req_lt_pow63
  have hnew_tn : (BitVec.ofNat 64 (bs.length + additional)).toNat = bs.length + additional := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_inline; intro ab _
  have halloc_eq : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep reserveInner_l2Dead.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32) := by
    rw [show reserveInner_l2Dead.allocas = [{ size := 32, align := 16 }] from (raiseFn_meta .erased reserveInner_l1Dead {}).2.2]
    change ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 32, align := 16 }] ab = _
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton, AtomSep.sepConj_emp]
  rw [halloc_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (AtomSep.pure_sepConj_elim_left fun hab32 => ?_)
  prog_steps_block
  rw [bv_and_1_eq_zero hbit0]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [evalOvfPred_addU_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; repeat prog_pure
  rw [shared_plus32_and7 hshal hshbnd]
  prog_steps_block
  rw [show (refCnt != 1#64) = true by simp [hrc_ne]]; simp only [↓reduceIte]
  prog_steps_block
  have halloc_b0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)).getLsbD 0 = true := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
      decide_true, Bool.true_and, halloc_flag]
  rw [bv_and_1_eq_zero_false halloc_b0]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv_add_ofNat_eq bs.length additional]
  prog_steps_block
  rw [bv_and_msb_eq_zero (by omega)]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hne_znew : (BitVec.ofNat 64 (bs.length + additional) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have hz := congrArg BitVec.toNat h; rw [hnew_tn, BitVec.toNat_zero] at hz; omega
  rw [hne_znew]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_ext_call! => _
  prog_steps_block
  prog_ext_call! => newPtr
  · dsimp only [aSpec, rdlAllocSpec]; rw [hnew_tn]
    exact ⟨by omega, hnewMax, by decide, by change 1 ≤ bs.length + additional; omega, hphys, hslots⟩
  · dsimp only; rw [hnew_tn, AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
    prog_steps_block
    rw [show (newPtr == 0#64) = false by simp [hnew_nz]]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv_ult_ofNat_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hne_zlen : (BitVec.ofNat 64 bs.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have hz := congrArg BitVec.toNat h; rw [hlen_tn, BitVec.toNat_zero] at hz; omega
    rw [hne_zlen]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [show ptsToUninit newPtr (bs.length + additional) =
        (ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) additional) by
      rw [hlen_tn]; exact ptsToUninit_add (by omega)]
    prog_ext_call! => _rvC
    · dsimp only [mSpec, memcpyUninitSpec]; rw [hlen_tn]
      exact ⟨rfl, by omega, hsrc⟩
    · prog_steps_block
      prog_steps_block
      prog_ext_call! => rvLd
      · dsimp only [lSpec, ldaddCleanSpec]; exact shared_plus32_mod8 hshal hshbnd
      · dsimp only [lSpec, ldaddCleanSpec]
        rw [AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun hrvLd => ?_
        subst rvLd
        prog_steps_block
        rw [show (refCnt != 1#64) = true by simp [hrc_ne]]; simp only [↓reduceIte]
        simp only [show (BitVec.ofNat 64 (8 + 8) : BitVec 64) = 16#64 from rfl,
          show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_solve, AtomSep.emp_sepConj]
        prog_steps_block
        simp only [Val.encodeLE, Val.as64]
        have hreclaim : (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length + additional))) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 newPtr) ∗
            ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
            |==> ptsToUninit (ab 0 + 8#64) 24 := by
          rw [show ab 0 + 16#64 = ab 0 + 8#64 + 8#64 by bv_solve,
              show ab 0 + 24#64 = ab 0 + 8#64 + 16#64 by bv_solve]
          exact forget_u64_triple (ab 0 + 8#64) (BitVec.ofNat 64 (bs.length + additional)) newPtr (BitVec.ofNat 64 bs.length)
        rw [show refCnt + 18446744073709551615#64 = refCnt - 1#64 from add_neg_one_eq_sub_one refCnt]
        refine Entails.trans (by sep_cancel : _ ⊢
            (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length + additional))) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 newPtr) ∗
             ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
            (ptsToU8 lseAddr dqLse lseFlag ∗
             ptsToU64 sharedPtr .full vecCap ∗ ptsToU64 (sharedPtr + 8#64) .full vecPtr ∗
             ptsToU64 (sharedPtr + 16#64) .full vecLen ∗ ptsToU64 (sharedPtr + 24#64) .full 0#64 ∗
             ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64) ∗
             ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) additional ∗
             block newPtr (bs.length + additional) ∗
             ptsToU64 selfPtr .full newPtr ∗
             ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + additional)) ∗
             ptsToU64 (selfPtr + 24#64) .full 1#64 ∗
             heap (physAvail - mallocPhysCost (bs.length + additional)) (slotsAvail - mallocSlotsCost (bs.length + additional)) ∗
             ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝))
          (Entails.trans (AtomSep.sepConj_mono_left _ hreclaim)
            (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
        rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
        dsimp only [matchGprList, bytesMutReserveInnerArcSharedCowSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (sepExists_intro _ newPtr))
        exact Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hab32 Entails.rfl) |>.trans
            (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl)))

end LibsignalBinary.Proofs.Wire.BytesReserve
