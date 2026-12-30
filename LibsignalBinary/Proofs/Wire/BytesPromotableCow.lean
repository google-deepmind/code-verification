/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.WireV5BytesPromotableOddCloneDecomp
import GeneratedLean.VDec.WireV5BytesPromotableEvenCloneDecomp
import GeneratedLean.VDec.WireV5BytesShallowCloneVecDecomp
import GeneratedLean.VDec.WireV5BytesPromotableOddToVecDecomp
import GeneratedLean.VDec.WireV5BytesPromotableEvenToVecDecomp
import GeneratedLean.VDec.WireV5BytesSharedToVecImplDecomp
import GeneratedLean.VDec.WireV5BytesPromotableOddToMutDecomp
import GeneratedLean.VDec.WireV5BytesPromotableEvenToMutDecomp
import GeneratedLean.VDec.WireV5BytesSharedToMutImplDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `bytes` Promotable `clone`, `to_vec`, and `to_mut` Proofs (`Wire.BytesPromotableCow`)

Proves the 12 promotable clone / conversion contracts of `WireBytesContracts` (`LibsignalBinary`)
via ProofLib V5 Tier-0 `MidProg` (`prog_inline`, `prog_steps`, `prog_ext_call!`, `prog_reclaim`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesPromotableCow
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (USER_VA_LIMIT leBytes64 word64OfBytesLE countLeadingZeros)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded emp
  pure_sepConj_elim_left pure_sepConj_intro_left pure_intro sepConj_mono_right sepConj_emp
  sepExists_intro sepExists_elim sepConj_assoc sepConj_comm
)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite TargetRef)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  promotableOddCloneSym promotableEvenCloneSym promotableOddToVecSym promotableEvenToVecSym
  promotableOddToMutSym promotableEvenToMutSym ldadd8RelaxSym cas8AcqRelSym
  WireBytesPlacement WireBytesLoadedCtx bytesMutOrigCapRepr bytesMutInlineData
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  promotableCloneArcSpec promotableCloneInlineSpec
  promotableToVecInlineSpec promotableToVecArcUniqueSpec
  promotableToMutInlineSpec promotableToMutArcUniqueSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  getLsbD_63_false_of_lt add_sub_cancel_off bv_add_ofNat_eq bv_add_no_carry_of_lt64
  shared_plus16_mod8 bytesSharedHeader_to_uninit24
)
open ProofLib.V4 (
  Val V4Fn CallConv CallConvTable CallConvId SymId AllocaId V4CallSpec
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AtomSymDesc
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout AtomLiveVeneersLoaded
  arm64V4Arch aapcs64CallConv callConvToCallSig? checkArm64Atom fnUsesTlsBase
  frameChunksNoLocalAllocas arm64CalleeHasJump26 frameChunksTopNonAllocaBytes
  atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds
)
open ProofLib.Core.V5 (wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee aapcs64GprVals matchGprList
  arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr abiCallOk_of_wpProgCall_sret_first
)
open GeneratedLean.VDec.WireV5BytesPromotableOddCloneDecomp (
  bytesPromotableOddClone_cc bytesPromotableOddClone_ccTable
  bytesPromotableOddClone_hints bytesPromotableOddClone_l1
)
open GeneratedLean.VDec.WireV5BytesPromotableEvenCloneDecomp (
  bytesPromotableEvenClone_cc bytesPromotableEvenClone_ccTable
  bytesPromotableEvenClone_hints bytesPromotableEvenClone_l1
)
open GeneratedLean.VDec.WireV5BytesShallowCloneVecDecomp (
  bytesShallowCloneVec_cc bytesShallowCloneVec_ccTable
  bytesShallowCloneVec_hints bytesShallowCloneVec_l1
)
open GeneratedLean.VDec.WireV5BytesPromotableOddToVecDecomp (
  bytesPromotableOddToVec_cc bytesPromotableOddToVec_ccTable
  bytesPromotableOddToVec_hints bytesPromotableOddToVec_l1
)
open GeneratedLean.VDec.WireV5BytesPromotableEvenToVecDecomp (
  bytesPromotableEvenToVec_cc bytesPromotableEvenToVec_ccTable
  bytesPromotableEvenToVec_hints bytesPromotableEvenToVec_l1
)
open GeneratedLean.VDec.WireV5BytesSharedToVecImplDecomp (
  bytesSharedToVecImpl_cc bytesSharedToVecImpl_ccTable
  bytesSharedToVecImpl_hints bytesSharedToVecImpl_l1
)
open GeneratedLean.VDec.WireV5BytesPromotableOddToMutDecomp (
  bytesPromotableOddToMut_cc bytesPromotableOddToMut_ccTable
  bytesPromotableOddToMut_hints bytesPromotableOddToMut_l1
)
open GeneratedLean.VDec.WireV5BytesPromotableEvenToMutDecomp (
  bytesPromotableEvenToMut_cc bytesPromotableEvenToMut_ccTable
  bytesPromotableEvenToMut_hints bytesPromotableEvenToMut_l1
)
open GeneratedLean.VDec.WireV5BytesSharedToMutImplDecomp (
  bytesSharedToMutImpl_cc bytesSharedToMutImpl_ccTable
  bytesSharedToMutImpl_hints bytesSharedToMutImpl_l1
)

/-! ## 1. Pure Slice, BitVector & V5 Dead-Block / Ext-Call Helpers -/

theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have h : BitVec.ofNat 64 x.toNat = x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  rw [← h]; exact getLsbD_63_false_of_lt hx

theorem readSlice_pair64_w0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  unfold AtomSep.Pure.readSlice; simp only [List.drop_zero]
  rw [List.take_of_length_le (l := leBytes64 a ++ leBytes64 b) (by simp)]
  exact AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

theorem readSlice_pair64_w8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  unfold AtomSep.Pure.readSlice; simp only [List.drop_zero]
  rw [List.take_of_length_le (l := leBytes64 a ++ leBytes64 b) (by simp),
      AtomSep.word64OfBytesLE_append_leBytes64_eight]
  exact AtomSep.word64OfBytesLE_leBytes64 b

theorem writeSlice_zero_readSlice_eq (bufBs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bufBs.length) :
    AtomSep.Pure.writeSlice bufBs 0 (AtomSep.Pure.readSlice bufBs off len) =
      (bufBs.drop off).take len ++ bufBs.drop len := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  have hlen : ((bufBs.drop off).take len).length = len := by simp [List.length_take]; omega
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hlen]

private theorem lsr59_zero_of_lt {off : Nat} (hoff : off < 2 ^ 59) :
    (BitVec.ofNat 64 off) >>> 59 = 0#64 :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)

private theorem add_ofNat_ne_self_of_pos_lt {base : BitVec 64} {off : Nat}
    (hpos : 0 < off) (hlt : off < 2 ^ 64) : base + BitVec.ofNat 64 off ≠ base := by
  intro heq
  have h0 : BitVec.ofNat 64 off = 0#64 := by
    simpa [BitVec.add_comm base, BitVec.add_sub_cancel] using congrArg (· - base) heq
  have htn : (BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at htn; omega

theorem bv_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm b d, ← bv_add_ofNat_eq d b, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem bv_not_lt_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_and_one_eq_zero_of_lsb_false {x : BitVec 64} (h : x.getLsbD 0 = false) :
    (x &&& 1#64) = 0#64 := by
  bv_solve

private theorem bv_and_one_ne_zero_of_lsb_true {x : BitVec 64} (h : x.getLsbD 0 = true) :
    (x &&& 1#64) ≠ 0#64 := by
  bv_solve

private theorem bv_and_sign_eq_zero_of_lsb63_false {x : BitVec 64} (h : x.getLsbD 63 = false) :
    (x &&& 9223372036854775808#64) = 0#64 := by
  bv_solve

private theorem bv_and7_eq_zero_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  bv_solve

private theorem bv_addU_ovf_false_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 a b = false := by
  simp [ProofLib.V4.evalOvfPred]; omega

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) :
    ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k
  | 0 => rfl
  | k + 1 => by
      simp only [ProofLib.V4.bvClz.go, AsmCore.countLeadingZeros.loop]
      split
      · rfl
      · exact bvClz_go_eq v k

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = countLeadingZeros v :=
  bvClz_go_eq v n

private theorem inline_data_repr_eq (cap : BitVec 64) :
    (if (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10))).ult 7#64 = true
      then 64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10)) else 7#64) =
      bytesMutOrigCapRepr cap := by
  rw [bvClz_eq_countLeadingZeros]
  unfold bytesMutOrigCapRepr
  have h : ((64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))).ult 7#64) =
      decide (64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10)) < 7#64) := by
    bv_solve
  rw [h]

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| (bytesMutOrigCapRepr cap <<< 2)) = bytesMutInlineData 0#64 cap := by
  unfold bytesMutInlineData; simp

private def markDeadHints (dead : List Nat) (tailSyms : List SymId)
    (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with
    blocks := hints.blocks.mapIdx fun i b =>
      if dead.contains i then { b with dead := true, insnsLen := 0, undefLocs := [] } else b
    callees := hints.callees.map fun c =>
      if tailSyms.contains c.sym then { c with stackNeed := hints.frameSize } else c }

private def markDeadFn (dead : List Nat) (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := fn.blocks.mapIdx fun i b =>
      if dead.contains i then { b with ops := [], term := .unreachable } else b }

private def raiseL2 (fn : V4Fn) : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased fn ProofLib.V4.L2.L2Hints.default

private def targetNotWeak : TargetRef → Bool
  | .sym _ true => false
  | _ => true

private theorem isUndefWeakTarget_false_of_notWeak (pl : LinkPlacement) {t : TargetRef}
    (h : targetNotWeak t = true) : pl.isUndefWeakTarget t = false := by
  cases t with
  | sym s w => cases w <;> simp [targetNotWeak, LinkPlacement.isUndefWeakTarget] at h ⊢
  | atom _ _ => rfl

private def extraAddrOf (pl : LinkPlacement) (hints : Arm64AtomHints) (s : SymId) : BitVec 64 :=
  match hints.syms.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
      match hints.callees.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private theorem find?_of_mem_nodup {α : Type _} {f : α → SymId} :
    ∀ {l : List α} {x : α}, (l.map f).Nodup → x ∈ l → l.find? (fun y => f y == f x) = some x
  | [], _, _, h => by cases h
  | a :: t, x, hnd, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp [List.find?]
      · have hne : f a ≠ f x := fun h => hnd.1 (List.mem_map.mpr ⟨x, hm, h.symm⟩)
        simp [List.find?, beq_eq_false_iff_ne.mpr hne, find?_of_mem_nodup hnd.2 hm]

private theorem find?_none_of_forall_ne {α : Type _} {f : α → SymId} {s : SymId} :
    ∀ {l : List α}, (∀ y ∈ l, f y ≠ s) → l.find? (fun y => f y == s) = none
  | [], _ => rfl
  | a :: t, hall => by
      have hne : f a ≠ s := hall a (List.mem_cons_self ..)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne,
        find?_none_of_forall_ne fun y hy => hall y (List.mem_cons_of_mem a hy)]

private theorem symAddrOf_of_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extra : SymId → BitVec 64} :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)} {c : Arm64ExtCallee onExit ctx ccTable .sysv},
      (cs.map (·.sym)).Nodup → c ∈ cs →
      Arm64ExtCallee.symAddrOf entrySym entryAddr cs extra c.sym = c.addr
  | [], _, _, h => by cases h
  | a :: t, c, hnd, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp [Arm64ExtCallee.symAddrOf]
      · have hne : c.sym ≠ a.sym := fun h => hnd.1 (List.mem_map.mpr ⟨c, hm, h⟩)
        simpa [Arm64ExtCallee.symAddrOf, hne] using symAddrOf_of_mem (entrySym := entrySym) (entryAddr := entryAddr) (extra := extra) hnd.2 hm

private theorem symAddrOf_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extra : SymId → BitVec 64} {s : SymId} (hs : s ≠ entrySym) :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)},
      (∀ c ∈ cs, c.sym ≠ s) →
      Arm64ExtCallee.symAddrOf entrySym entryAddr cs extra s = extra s
  | [], _ => by simp [Arm64ExtCallee.symAddrOf, hs]
  | a :: t, hall => by
      have hne : s ≠ a.sym := Ne.symm (hall a (List.mem_cons_self ..))
      simpa [Arm64ExtCallee.symAddrOf, hne] using
        symAddrOf_of_not_mem (entrySym := entrySym) (entryAddr := entryAddr) (extra := extra) hs
          fun c hc => hall c (List.mem_cons_of_mem a hc)

private theorem symAddrOf_self {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extra : SymId → BitVec 64} :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)},
      entrySym ∉ cs.map (·.sym) →
      Arm64ExtCallee.symAddrOf entrySym entryAddr cs extra entrySym = entryAddr
  | [], _ => by simp [Arm64ExtCallee.symAddrOf]
  | a :: t, hni => by
      simp only [List.map_cons, List.mem_cons, not_or] at hni
      simpa [Arm64ExtCallee.symAddrOf, hni.1] using
        symAddrOf_self (entrySym := entrySym) (entryAddr := entryAddr) (extra := extra) hni.2

private theorem stackOf_of_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat} :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)} {c : Arm64ExtCallee onExit ctx ccTable .sysv},
      (cs.map (·.sym)).Nodup → c ∈ cs →
      Arm64ExtCallee.stackOf entrySym entryStack cs c.sym = c.stackNeed
  | [], _, _, h => by cases h
  | a :: t, c, hnd, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp [Arm64ExtCallee.stackOf]
      · have hne : c.sym ≠ a.sym := fun h => hnd.1 (List.mem_map.mpr ⟨c, hm, h⟩)
        simpa [Arm64ExtCallee.stackOf, hne] using stackOf_of_mem (entrySym := entrySym) (entryStack := entryStack) hnd.2 hm

private theorem stackOf_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat} {s : SymId} (hs : s ≠ entrySym) :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)},
      (∀ c ∈ cs, c.sym ≠ s) →
      Arm64ExtCallee.stackOf entrySym entryStack cs s = 0
  | [], _ => by simp [Arm64ExtCallee.stackOf, hs]
  | a :: t, hall => by
      have hne : s ≠ a.sym := Ne.symm (hall a (List.mem_cons_self ..))
      simpa [Arm64ExtCallee.stackOf, hne] using
        stackOf_of_not_mem (entrySym := entrySym) (entryStack := entryStack) hs
          fun c hc => hall c (List.mem_cons_of_mem a hc)

private theorem stackOf_self {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat} :
    ∀ {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)},
      entrySym ∉ cs.map (·.sym) →
      Arm64ExtCallee.stackOf entrySym entryStack cs entrySym = entryStack
  | [], _ => by simp [Arm64ExtCallee.stackOf]
  | a :: t, hni => by
      simp only [List.map_cons, List.mem_cons, not_or] at hni
      simpa [Arm64ExtCallee.stackOf, hni.1] using
        stackOf_self (entrySym := entrySym) (entryStack := entryStack) hni.2

private theorem liveVen_of_allowed (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then allowed.contains r.offset else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have h1 := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  obtain ⟨b, hb, hnd, hlo, hhi⟩ := hlive
  have hany : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hany, ↓reduceIte] at h1
  exact hnone r.offset (List.contains_iff_mem.mp h1)

private theorem calleeOk_nil {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {hints : Arm64AtomHints} {maxCalleeStack entryStack : Nat} :
    ∀ c ∈ ([] : List (Arm64ExtCallee onExit ctx ccTable .sysv)),
      (∀ d ∈ hints.syms, d.sym ≠ c.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c.sym →
        c.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c.stackNeed ≤ maxCalleeStack)) ∧
      c.stackNeed ≤ entryStack := by
  intro _ h; cases h

private theorem calleeOk_cons {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {hints : Arm64AtomHints} {maxCalleeStack entryStack : Nat}
    {c : Arm64ExtCallee onExit ctx ccTable .sysv} {cs : List (Arm64ExtCallee onExit ctx ccTable .sysv)}
    (symId : SymId) (target : TargetRef) (addend : Int) (isNonTail : Bool)
    (hSym : c.sym = symId)
    (hAddr : c.addr = pl.resolveTarget target addend)
    (hStack : isNonTail = true → c.stackNeed ≤ maxCalleeStack)
    (hEntry : c.stackNeed ≤ entryStack)
    (hRest : ∀ c' ∈ cs,
      (∀ d ∈ hints.syms, d.sym ≠ c'.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c'.sym →
        c'.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c'.stackNeed ≤ maxCalleeStack)) ∧
      c'.stackNeed ≤ entryStack)
    (hNotSym : hints.syms.all (fun d => d.sym != symId) = true := by decide)
    (hFilt : (hints.callees.filter (fun d => d.sym == symId)).map
      (fun d => (d.target, d.addend, decide (d.stackNeed ≤ hints.maxCalleeStack))) = [(target, addend, isNonTail)] := by rfl) :
    ∀ c' ∈ c :: cs,
      (∀ d ∈ hints.syms, d.sym ≠ c'.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c'.sym →
        c'.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c'.stackNeed ≤ maxCalleeStack)) ∧
      c'.stackNeed ≤ entryStack := by
  intro c' hc'
  simp only [List.mem_cons] at hc'
  rcases hc' with rfl | hc'
  · refine ⟨fun d hd => by
      have h1 := List.all_eq_true.mp hNotSym d hd
      rw [hSym]; exact bne_iff_ne.mp h1,
    fun d hd heq => ?_, hEntry⟩
    have hmem : d ∈ hints.callees.filter (fun d => d.sym == symId) :=
      List.mem_filter.mpr ⟨hd, beq_iff_eq.mpr (heq.trans hSym)⟩
    have hmap : (d.target, d.addend, decide (d.stackNeed ≤ hints.maxCalleeStack)) ∈ [(target, addend, isNonTail)] := by
      rw [← hFilt]; exact List.mem_map.mpr ⟨d, hmem, rfl⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hmap
    rcases hmap with ⟨ht, ha, hnt⟩
    rw [ht, ha]
    exact ⟨hAddr, fun hle => hStack (hnt.symm.trans (decide_eq_true hle))⟩
  · exact hRest c' hc'

private structure DeadAtomCert (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (l1 l2 : V4Fn) : Prop where
  hL2 : l2 = raiseL2 l1
  hcc : ccTable.lookup l1.cc = some cc
  hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs
  hNoTls : fnUsesTlsBase l1 = false
  hChk : checkArm64Atom atom ccTable hints l1 = true
  hMeta : hints.callees.all (fun d => d.flavor == .sysv && targetNotWeak d.target && d.sym != 99) = true
  hSymsMeta : hints.syms.all (fun d => d.sym != 99 && !(hints.callees.any (·.sym == d.sym))) = true
  hCalleeNodup : (hints.callees.map (·.sym)).Nodup
  hSymNodup : (hints.syms.map (·.sym)).Nodup
  hDataRefs : hints.dataRefs = []
  hIndCallees : hints.indCallees = []
  hGotPairs : hints.gotPairs = []
  hTlsDescRefs : hints.tlsDescRefs = []
  hIndCalls : hints.indCalls = []
  hGotRefs : hints.gotRefs = []
  hTailAllocCallees : hints.tailAllocCallees = []
  hIndCalleesExt : hints.indCalleesExt = []
  hTailAllocIndCallees : hints.tailAllocIndCallees = []
  hJumpTablesExt : hints.jumpTablesExt = []
  hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true

private theorem mkDeadCert {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {l1 l2 : V4Fn}
    (hL2 : l2 = raiseL2 l1 := by rfl)
    (hcc : ccTable.lookup l1.cc = some cc := by decide)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs := by exact fun _ h => h)
    (hNoTls : fnUsesTlsBase l1 = false := by decide +kernel)
    (hChk : checkArm64Atom atom ccTable hints l1 = true := by decide +kernel)
    (hMeta : hints.callees.all (fun d => d.flavor == .sysv && targetNotWeak d.target && d.sym != 99) = true := by decide +kernel)
    (hSymsMeta : hints.syms.all (fun d => d.sym != 99 && !(hints.callees.any (·.sym == d.sym))) = true := by decide +kernel)
    (hCalleeNodup : (hints.callees.map (·.sym)).Nodup := by decide +kernel)
    (hSymNodup : (hints.syms.map (·.sym)).Nodup := by decide +kernel)
    (h1 : hints.dataRefs = [] := by rfl) (h2 : hints.indCallees = [] := by rfl)
    (h3 : hints.gotPairs = [] := by rfl) (h4 : hints.tlsDescRefs = [] := by rfl)
    (h5 : hints.indCalls = [] := by rfl) (h6 : hints.gotRefs = [] := by rfl)
    (h7 : hints.tailAllocCallees = [] := by rfl) (h8 : hints.indCalleesExt = [] := by rfl)
    (h9 : hints.tailAllocIndCallees = [] := by rfl) (h10 : hints.jumpTablesExt = [] := by rfl)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true := by decide +kernel) :
    DeadAtomCert atom ccTable cc hints l1 l2 :=
  ⟨hL2, hcc, hPres, hNoTls, hChk, hMeta, hSymsMeta, hCalleeNodup, hSymNodup,
   h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hNoStxr⟩

private theorem lowerSound_of_cert
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {l1 l2 : V4Fn}
    {callees : List (Arm64ExtCallee onExit ctx ccTable .sysv)}
    {entryStack maxCalleeStack : Nat} {envCtx : Arm64EnvCtx}
    (cert : DeadAtomCert atom ccTable cc hints l1 l2)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : emp ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hFrame : hints.frameSize + maxCalleeStack = entryStack)
    (hNodup : (callees.map (·.sym)).Nodup)
    (hCalleeOk : ∀ c ∈ callees,
      (∀ d ∈ hints.syms, d.sym ≠ c.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c.sym →
        c.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c.stackNeed ≤ maxCalleeStack)) ∧
      c.stackNeed ≤ entryStack)
    (hTailTop : frameChunksNoLocalAllocas hints.chunks = true ∨
      ∀ c ∈ callees, ∀ d ∈ hints.callees, d.sym = c.sym →
        arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        c.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks)
    (hSa : envCtx.symAddr = Arm64ExtCallee.symAddrOf 99 (pl.atomAddr atom.id) callees (extraAddrOf pl hints))
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
      ccTable.lookup cId = some c →
      callConvToCallSig? c (Arm64ExtCallee.stackOf 99 entryStack callees s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit
        (Arm64ExtCallee.symAddrOf 99 (pl.atomAddr atom.id) callees (extraAddrOf pl hints) s)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      entryStack .sysv (FrameChunksAbLayout hints.frameSize hints.chunks) l2 := by
  have hL2 := cert.hL2; subst hL2 hFrame
  have hMetaMem : ∀ d ∈ hints.callees, d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧ d.sym ≠ 99 := by
    intro d hd
    have h1 := List.all_eq_true.mp cert.hMeta d hd
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hfl : d.flavor = .sysv := by
      cases hf : d.flavor <;> first | rfl | (rw [hf] at h1; exact absurd h1.1.1 (by decide))
    exact ⟨hfl, isUndefWeakTarget_false_of_notWeak pl h1.1.2, h1.2⟩
  have hSymDisj : ∀ s ∈ hints.syms, s.sym ≠ 99 ∧ ∀ d ∈ hints.callees, d.sym ≠ s.sym := by
    intro s hs
    have h1 := List.all_eq_true.mp cert.hSymsMeta s hs
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false] at h1
    exact ⟨h1.1, fun d hd hEq => h1.2 d hd (beq_iff_eq.mpr hEq)⟩
  have hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack →
      Arm64ExtCallee.stackOf 99 (hints.frameSize + maxCalleeStack) callees d.sym ≤ maxCalleeStack := by
    intro d hd hle
    by_cases hex : ∃ c ∈ callees, c.sym = d.sym
    · obtain ⟨c, hc, hsym⟩ := hex
      rw [← hsym, stackOf_of_mem hNodup hc]
      exact ((hCalleeOk c hc).2.1 d hd hsym.symm).2 hle
    · rw [stackOf_of_not_mem (hMetaMem d hd).2.2 fun c hc hEq => hex ⟨c, hc, hEq⟩]; exact Nat.zero_le _
  have hTailLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      Arm64ExtCallee.stackOf 99 (hints.frameSize + maxCalleeStack) callees d.sym ≤ hints.frameSize + maxCalleeStack := by
    intro d hd _
    by_cases hex : ∃ c ∈ callees, c.sym = d.sym
    · obtain ⟨c, hc, hsym⟩ := hex
      rw [← hsym, stackOf_of_mem hNodup hc]
      exact (hCalleeOk c hc).2.2
    · rw [stackOf_of_not_mem (hMetaMem d hd).2.2 fun c hc hEq => hex ⟨c, hc, hEq⟩]; exact Nat.zero_le _
  have hTT : frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        Arm64ExtCallee.stackOf 99 (hints.frameSize + maxCalleeStack) callees d.sym ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
    rcases hTailTop with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr fun d hd hj hle => ?_)
      by_cases hex : ∃ c ∈ callees, c.sym = d.sym
      · obtain ⟨c, hc, hsym⟩ := hex
        rw [← hsym, stackOf_of_mem hNodup hc]
        exact h c hc d hd hsym.symm hj hle
      · rw [stackOf_of_not_mem (hMetaMem d hd).2.2 fun c hc hEq => hex ⟨c, hc, hEq⟩]; exact Nat.zero_le _
  have hTarget : ∀ d ∈ hints.callees, d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend =
        Arm64ExtCallee.symAddrOf 99 (pl.atomAddr atom.id) callees (extraAddrOf pl hints) d.sym := by
    intro d hd
    refine ⟨(hMetaMem d hd).1, (hMetaMem d hd).2.1, ?_⟩
    by_cases hex : ∃ c ∈ callees, c.sym = d.sym
    · obtain ⟨c, hc, hsym⟩ := hex
      rw [← hsym, symAddrOf_of_mem hNodup hc]
      exact ((hCalleeOk c hc).2.1 d hd hsym.symm).1.symm
    · rw [symAddrOf_of_not_mem (hMetaMem d hd).2.2 fun c hc hEq => hex ⟨c, hc, hEq⟩]
      unfold extraAddrOf
      rw [find?_none_of_forall_ne (fun s hs hEq => (hSymDisj s hs).2 d hd hEq.symm),
          find?_of_mem_nodup cert.hCalleeNodup hd]
  have hSyms : ∀ s ∈ hints.syms, envCtx.symAddr s.sym = pl.resolveTarget s.target s.addend := by
    intro s hs; rw [hSa]
    have hnot : ∀ c ∈ callees, c.sym ≠ s.sym := fun c hc hEq => (hCalleeOk c hc).1 s hs hEq.symm
    rw [symAddrOf_of_not_mem (hSymDisj s hs).1 hnot]
    unfold extraAddrOf
    rw [find?_of_mem_nodup cert.hSymNodup hs]
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (hPers := hPers)
    (ProofLib.V4.L2.raiseFn_meta .erased l1 ProofLib.V4.L2.L2Hints.default).2.2 (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit atom pl ctx
      ccTable cc hints l1 envCtx maxCalleeStack
      (fun d => Arm64ExtCallee.stackOf 99 (hints.frameSize + maxCalleeStack) callees d.sym)
      cert.hcc cert.hPres cert.hNoTls hCode (Entails.trans (AtomSep.affine_elim ctx) hVen)
      cert.hChk hStackLe hTailLe (Arm64ExtCallee.lowerCallsBridge hEnvCalls hTarget)
      (hDataRefs := fun _ h => by rw [cert.hDataRefs] at h; cases h)
      (hIndStackLe := fun _ h _ => by rw [cert.hIndCallees] at h; cases h)
      (hTailIndStackLe := fun _ h _ => by rw [cert.hIndCallees] at h; cases h)
      (hCallsInd := fun _ _ _ _ _ h => by rw [cert.hIndCallees] at h; cases h)
      (hGotPairs := fun _ h => by rw [cert.hGotPairs] at h; cases h)
      (hTlsDescRefs := fun _ h => by rw [cert.hTlsDescRefs] at h; cases h)
      (hTailTop := hTT)
      (hIndCalls := fun _ _ _ _ h => by rw [cert.hIndCalls] at h; cases h)
      (hGotRefs := fun _ h => by rw [cert.hGotRefs] at h; cases h)
      (hSyms := hSyms)
      (hNoTailAlloc := fun _ h => by rw [cert.hTailAllocCallees] at h; cases h)
      (hNoIndExt := fun _ h => by rw [cert.hIndCalleesExt] at h; cases h)
      (hNoTailInd := cert.hTailAllocIndCallees)
      (hJumpTablesExt := fun _ h => by rw [cert.hJumpTablesExt] at h; cases h)
      (hNoStxr := cert.hNoStxr))

private theorem abiCallOk_dead_gpr
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {hints : Arm64AtomHints} {l1 l2 : V4Fn} {abiSpec : AbiSpec}
    (nArgs nRets : Nat)
    (cert : DeadAtomCert atom ccTable (aapcs64CallConv nArgs nRets 0 0 false) hints l1 l2)
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (maxCalleeStack entryStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : emp ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hFrame : hints.frameSize + maxCalleeStack = entryStack)
    (hStack : entryStack ≤ abiSpec.stackNeed)
    (hNodup : (callees.map (·.sym)).Nodup)
    (hSelfNotIn : (99 : SymId) ∉ callees.map (·.sym))
    (hCalleeOk : ∀ c ∈ callees,
      (∀ d ∈ hints.syms, d.sym ≠ c.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c.sym →
        c.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c.stackNeed ≤ maxCalleeStack)) ∧
      c.stackNeed ≤ entryStack)
    (hTailTop : frameChunksNoLocalAllocas hints.chunks = true ∨
      ∀ c ∈ callees, ∀ d ∈ hints.callees, d.sym = c.sym →
        arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        c.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 99 0 l2 (FrameChunksAbLayout hints.frameSize hints.chunks))
        (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) callees (extraAddrOf pl hints))
        { tlsBase := 0#64 } (fun o _ => onExit o) 99 0
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup 0 = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraAddrOf pl hints) hEntryCc hNodup hSelfNotIn
    fun envCtx hSa _ _ hEnvCalls =>
      lowerSound_of_cert cert hCode hVen hFrame hNodup hCalleeOk hTailTop hSa hEnvCalls
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_self hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_self hSelfNotIn] using hRes

private theorem abiCallOk_dead_sret
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {l1 l2 : V4Fn} {abiSpec : AbiSpec}
    (nArgs : Nat)
    (cert : DeadAtomCert atom ccTable cc hints l1 l2)
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (maxCalleeStack entryStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : emp ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hFrame : hints.frameSize + maxCalleeStack = entryStack)
    (hStack : entryStack ≤ abiSpec.stackNeed)
    (hNodup : (callees.map (·.sym)).Nodup)
    (hSelfNotIn : (99 : SymId) ∉ callees.map (·.sym))
    (hCalleeOk : ∀ c ∈ callees,
      (∀ d ∈ hints.syms, d.sym ≠ c.sym) ∧
      (∀ d ∈ hints.callees, d.sym = c.sym →
        c.addr = pl.resolveTarget d.target d.addend ∧
        (d.stackNeed ≤ hints.maxCalleeStack → c.stackNeed ≤ maxCalleeStack)) ∧
      c.stackNeed ≤ entryStack)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf 99 0 l2 (FrameChunksAbLayout hints.frameSize hints.chunks))
          (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr atom.id) callees (extraAddrOf pl hints))
          { tlsBase := 0#64 } (fun o _ => onExit o) 99 0
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup 0 = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack .sysv = some (CallSig.sret nArgs entryStack .sysv) := by rfl)
    (hTailTop : frameChunksNoLocalAllocas hints.chunks = true := by decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraAddrOf pl hints) hEntryCc hNodup hSelfNotIn
    fun envCtx hSa _ _ hEnvCalls =>
      lowerSound_of_cert cert hCode hVen hFrame hNodup hCalleeOk (Or.inl hTailTop) hSa hEnvCalls
  have hStEq := stackOf_self (entryStack := entryStack) hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack)
    preFn postFn hPre hPost hWp (by rw [hStEq]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_self hSelfNotIn] using hRes

private def mkLdaddCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag old0))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun xs => match xs with
      | [_, p] => ⌜p.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 p .full old0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [v, p], [r0] => ⌜r0 = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 p .full (old0 + v)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals, aarch64Ldadd8Spec]; exact Entails.rfl)
    (fun rb rb' => by
      simp only [aapcs64GprVals, aarch64Ldadd8Spec]
      refine pure_sepConj_elim_left fun h => ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro h.1)) (Entails.of_eq (sepConj_comm _ _))))
    hOk hCc

private def mkCasCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag old0))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (fun xs => match xs with
      | [_, _, p] => ⌜p.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 p .full old0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [e, d, p], [r0] =>
          ⌜r0 = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 p .full (if old0 == e then d else old0)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals, aarch64Cas8AcqRelSpec, VerifiedLibraries.RustStd.aarch64Cas8AcqSpec]; exact Entails.rfl)
    (fun rb rb' => by
      simp only [aapcs64GprVals, aarch64Cas8AcqRelSpec, VerifiedLibraries.RustStd.aarch64Cas8AcqSpec]
      refine pure_sepConj_elim_left fun h => ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro h.1)) (Entails.of_eq (sepConj_comm _ _))))
    hOk hCc

private def mkShimCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx rustNoAllocShimSpec)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0 addr
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => by simp only [rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ _ => by simp only [rustNoAllocShimSpec]; exact Entails.rfl)
    hOk hCc

private def mkAllocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
            mallocPhysCost sz.toNat ≤ physAvail ∧ mallocSlotsCost sz.toNat ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + sz.toNat ≤ USER_VA_LIMIT ∧
            p.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit p sz.toNat ∗ block p sz.toNat ∗
          heap (physAvail - mallocPhysCost sz.toNat) (slotsAvail - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [aapcs64GprVals, rdlAllocSpec]; exact Entails.rfl)
    hOk hCc

private def mkDeallocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (nRets : Nat) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail freeStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail freeStackNeed))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 nRets 0 0 false) := by decide)
    (hR : nRets ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 nRets addr
    (fun xs => match xs with
      | [p, _, _] =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => heap (physAvail + freePhysRefund req) slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, freeBlockBudgetSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [freeBlockBudgetSpec]; exact Entails.rfl)
    hOk hCc (hR := hR)

private def mkMemmoveCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr base : BitVec 64)
    (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hOk : AbiCallOk onExit addr ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜dst = base + BitVec.ofNat 64 dstOff ∧ src = base + BitVec.ofNat 64 srcOff ∧
            dstOff + n.toNat ≤ bufBs.length ∧ srcOff + n.toNat ≤ bufBs.length ∧
            n.toNat < 2 ^ 63 ∧ base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
          ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _, n], [r0] =>
          ⌜r0 = dst⌝ ∗ ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n.toNat))
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals, memmoveInBufSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [aapcs64GprVals, memmoveInBufSpec]; exact Entails.of_eq (sepConj_comm _ _))
    hOk hCc

/-! ## 2. `promotable_{odd,even}_clone` (`KIND_ARC` & `shallow_clone_vec` `KIND_VEC`) -/

private def oddCloneHints' : Arm64AtomHints := markDeadHints [4] [2] bytesPromotableOddClone_hints
private def oddCloneL1' : V4Fn := markDeadFn [4] bytesPromotableOddClone_l1
private def oddCloneL2' : V4Fn := raiseL2 oddCloneL1'
private theorem oddCloneCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom
      bytesPromotableOddClone_ccTable bytesPromotableOddClone_cc oddCloneHints' oddCloneL1' oddCloneL2' :=
  mkDeadCert
private theorem oddClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom oddCloneHints' pl :=
  liveVen_of_allowed _ _ pl [0x2c, 0x78] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl; exact hpl.ven_odd_clone_ldadd; exact hpl.ven_odd_clone_shallow)

private def evenCloneHints' : Arm64AtomHints := markDeadHints [4] [2] bytesPromotableEvenClone_hints
private def evenCloneL1' : V4Fn := markDeadFn [4] bytesPromotableEvenClone_l1
private def evenCloneL2' : V4Fn := raiseL2 evenCloneL1'
private theorem evenCloneCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom
      bytesPromotableEvenClone_ccTable bytesPromotableEvenClone_cc evenCloneHints' evenCloneL1' evenCloneL2' :=
  mkDeadCert
private theorem evenClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom evenCloneHints' pl :=
  liveVen_of_allowed _ _ pl [0x2c, 0x78] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl; exact hpl.ven_even_clone_ldadd; exact hpl.ven_even_clone_shallow)

private def cloneArcPre (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      ⌜a0 = dataPtr ∧ a1 = ptr ∧ a2 = len ∧ s0 = sretPtr ∧
        dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
        sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
        refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
      ptsToU64 (sharedPtr + 16#64) .full refCnt ∗ ptsToUninit sretPtr 32
  | _ => ⌜False⌝

private def cloneArcPost (pl : LinkPlacement) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
  ptsToU64 (sharedPtr + 16#64) .full (refCnt + 1#64) ∗
  BytesValOwn sretPtr (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id) ptr len sharedPtr

theorem promotable_odd_clone_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
      (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData) := by
  rw [hpl.sym_promotable_odd_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cLd := mkLdaddCallee (ccTable := bytesPromotableOddClone_ccTable) 0 1 (pl.symAddr ldadd8RelaxSym) lseAddr dqLse lseFlag refCnt hldadd
  refine abiCallOk_dead_sret 3 oddCloneCert [cLd] 0 48 hcode (oddClone_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.sym ldadd8RelaxSym false) 0 true rfl
      (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
      (fun _ => Nat.le_refl _) (Nat.zero_le _) calleeOk_nil)
    (cloneArcPre lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData)
    (cloneArcPost pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData)
    (fun rb => by simp only [aapcs64GprVals, promotableCloneArcSpec, cloneArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableCloneArcSpec, cloneArcPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [cloneArcPre, cloneArcPost]
          ipm enter as [hCtx, [pure hPre, hLse, hData, hRc, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩
          subst hx0 hx1 hx2 hx8
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hmod7 := bv_and7_eq_zero_of_mod8 hdal
          have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0
          have hb63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_toNat_lt href63)
          ipm exit
          prog_inline; intro ab _; prog_enter; repeat prog_pure
          simp only [hmod7]; prog_steps
          simp only [hb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          prog_ext_call! => r0
          ipm enter as [[pure hr0, hLse, hRc], hRest]; subst hr0; ipm exit
          prog_steps
          simp only [hb63, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch]
          simp only [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, extraAddrOf,
            oddCloneHints', markDeadHints, bytesPromotableOddClone_hints,
            cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, List.foldr, List.find?,
            show ((1 : SymId) == 0) = false from rfl, show ((1 : SymId) == 99) = false from rfl,
            show ((1 : SymId) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
            LinkPlacement.resolveTarget_atom_zero, show BitVec.ofNat 64 (16 + 8) = 24#64 from rfl,
            matchGprList, BytesValOwn, ptsToU64]
          sep_perm)

theorem promotable_even_clone_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
      (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData) := by
  rw [hpl.sym_promotable_even_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cLd := mkLdaddCallee (ccTable := bytesPromotableEvenClone_ccTable) 0 1 (pl.symAddr ldadd8RelaxSym) lseAddr dqLse lseFlag refCnt hldadd
  refine abiCallOk_dead_sret 3 evenCloneCert [cLd] 0 48 hcode (evenClone_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.sym ldadd8RelaxSym false) 0 true rfl
      (by simp [cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk])
      (fun _ => Nat.le_refl _) (Nat.zero_le _) calleeOk_nil)
    (cloneArcPre lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData)
    (cloneArcPost pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr refCnt dqData)
    (fun rb => by simp only [aapcs64GprVals, promotableCloneArcSpec, cloneArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableCloneArcSpec, cloneArcPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [cloneArcPre, cloneArcPost]
          ipm enter as [hCtx, [pure hPre, hLse, hData, hRc, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩
          subst hx0 hx1 hx2 hx8
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hmod7 := bv_and7_eq_zero_of_mod8 hdal
          have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0
          have hb63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_toNat_lt href63)
          ipm exit
          prog_inline; intro ab _; prog_enter; repeat prog_pure
          simp only [hmod7]; prog_steps
          simp only [hb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          prog_ext_call! => r0
          ipm enter as [[pure hr0, hLse, hRc], hRest]; subst hr0; ipm exit
          prog_steps
          simp only [hb63, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch]
          simp only [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, extraAddrOf,
            evenCloneHints', markDeadHints, bytesPromotableEvenClone_hints,
            cLd, mkLdaddCallee, Arm64ExtCallee.ofAbiCallOk, List.foldr, List.find?,
            show ((1 : SymId) == 0) = false from rfl, show ((1 : SymId) == 99) = false from rfl,
            show ((1 : SymId) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
            LinkPlacement.resolveTarget_atom_zero, show BitVec.ofNat 64 (16 + 8) = 24#64 from rfl,
            matchGprList, BytesValOwn, ptsToU64]
          sep_perm)

private def shallowCloneVecPre (heap : Nat → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2, a3, a4, a5] =>
      let cap := off + len
      ⌜a0 = sretPtr ∧ a1 = dataPtr ∧ a2 = dataVal ∧ a3 = origPtr ∧ a4 = ptr ∧ a5 = BitVec.ofNat 64 len ∧
        dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ ptr = origPtr + BitVec.ofNat 64 off ∧
        origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr .full dataVal ∗
      ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def shallowCloneVecPost (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail : Nat) : SepProp :=
  let cap := off + len
  ∃ₛ sharedPtr : BitVec 64,
    ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
      sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr .full sharedPtr ∗
    BytesSharedHeaderOwn sharedPtr origPtr (BitVec.ofNat 64 cap) 2#64 ∗ block sharedPtr 24 ∗
    BytesValOwn sretPtr (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
      ptr (BitVec.ofNat 64 len) sharedPtr ∗
    heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)

private def shallowCloneVecSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb => shallowCloneVecPre heap lseAddr dqLse lseFlag sretPtr dataPtr dataVal origPtr ptr
    off len physAvail slotsAvail [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5]
  post := fun _ _ => shallowCloneVecPost pl heap block lseAddr dqLse lseFlag sretPtr dataPtr origPtr ptr
    off len physAvail slotsAvail

private def shallowHints' : Arm64AtomHints := markDeadHints [4, 5, 6, 7, 8, 9] [] bytesShallowCloneVec_hints
private def shallowL1' : V4Fn := markDeadFn [4, 5, 6, 7, 8, 9] bytesShallowCloneVec_l1
private def shallowL2' : V4Fn := raiseL2 shallowL1'
private theorem shallowCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom
      bytesShallowCloneVec_ccTable (aapcs64CallConv 6 0 0 0 false) shallowHints' shallowL1' shallowL2' :=
  mkDeadCert
private theorem shallow_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom shallowHints' pl :=
  liveVen_of_allowed _ _ pl [0x30, 0x3c, 0x6c] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact hpl.ven_shallow_shim
    · exact hpl.ven_shallow_alloc
    · exact hpl.ven_shallow_cas)

private theorem shallow_clone_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id) ctx
      (shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cShim := mkShimCallee (ccTable := bytesShallowCloneVec_ccTable) 0 1 (pl.symAddr rustNoAllocShimSym) hshim
  let cAlloc := mkAllocCallee (ccTable := bytesShallowCloneVec_ccTable) 1 2 (pl.symAddr rustAllocSym)
    heap block physAvail slotsAvail allocStackNeed halloc
  let cCas := mkCasCallee (ccTable := bytesShallowCloneVec_ccTable) 2 3 (pl.symAddr cas8AcqRelSym)
    lseAddr dqLse lseFlag dataVal hcas
  refine abiCallOk_dead_gpr 6 0 shallowCert [cShim, cAlloc, cCas] allocStackNeed (80 + allocStackNeed)
    hcode (shallow_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([0, 1, 2] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0, 1, 2] : List SymId); decide)
    (calleeOk_cons 0 (.sym rustNoAllocShimSym false) 0 true rfl
      (by simp [cShim, mkShimCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.zero_le _) (Nat.zero_le _)
      (calleeOk_cons 1 (.sym rustAllocSym false) 0 true rfl
        (by simp [cAlloc, mkAllocCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.le_refl _)
        (by dsimp only [cAlloc, mkAllocCallee, Arm64ExtCallee.ofAbiCallOk, rdlAllocSpec]; omega)
        (calleeOk_cons 2 (.sym cas8AcqRelSym false) 0 true rfl
          (by simp [cCas, mkCasCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.zero_le _) (Nat.zero_le _)
          calleeOk_nil)))
    (Or.inl (by decide))
    (shallowCloneVecPre heap lseAddr dqLse lseFlag sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail)
    (fun _ _ => shallowCloneVecPost pl heap block lseAddr dqLse lseFlag sretPtr dataPtr origPtr ptr off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, shallowCloneVecSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [shallowCloneVecSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2, a3, a4, a5] =>
          dsimp only [shallowCloneVecPre, shallowCloneVecPost]
          ipm enter as [hCtx, [pure hPre, hLse, hData, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hdal, hdbnd, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
          subst hx0 hx1 hx2 hx3 hx4 hx5 hptr
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
          ipm exit
          prog_inline; intro ab _; prog_steps
          prog_ext_call! => _
          prog_steps
          prog_ext_call! => sharedPtr
          ipm enter as [[pure hShP, hU24, hBlk, hHeap'], hRest]
          rcases hShP with ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
          ipm exit
          prog_steps; prog_branch_grind; prog_steps
          rw [add_sub_cancel_off a3 off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]
          prog_steps
          prog_ext_call! => rCas
          ipm enter as [[pure hrCas, hLse', hData'], hRest]
          subst hrCas
          simp only [beq_self_eq_true, ↓reduceIte] at *
          ipm exit
          prog_steps; prog_branch_grind; prog_steps
          dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch]
          simp only [ProofLib.V4.Tactics.val_encodeLE_w64, Arm64ExtCallee.envCtxOf_symAddr,
            Arm64ExtCallee.symAddrOf, extraAddrOf, shallowHints', markDeadHints, bytesShallowCloneVec_hints,
            cShim, cAlloc, cCas, mkShimCallee, mkAllocCallee, mkCasCallee, Arm64ExtCallee.ofAbiCallOk,
            List.foldr, List.find?,
            show ((3 : SymId) == 0) = false from rfl, show ((3 : SymId) == 1) = false from rfl,
            show ((3 : SymId) == 2) = false from rfl, show ((3 : SymId) == 99) = false from rfl,
            show ((3 : SymId) == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte,
            LinkPlacement.resolveTarget_atom_zero, show BitVec.ofNat 64 (16 + 8) = 24#64 from rfl,
            show (24#64).toNat = 24 from rfl, matchGprList, BytesSharedHeaderOwn, BytesValOwn, ptsToU64]
          rw [BitVec.add_assoc sharedPtr 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
          refine Entails.trans ?_ (sepExists_intro _ sharedPtr)
          refine pure_sepConj_intro_left ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩ ?_
          sep_perm)

private def cloneInlinePre (heap : Nat → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal origPtr ptr sretPtr : BitVec 64)
    (off len physAvail slotsAvail : Nat) (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      let cap := off + len
      ⌜a0 = dataPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
        dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
        dataVal.getLsbD 0 = true ∧ ptr = origPtr + BitVec.ofNat 64 off ∧
        origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr .full dataVal ∗
      ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def mkShallowCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hOk : AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id) ctx
      (shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed))
    (hCc : ccTable.lookup 2 = some (aapcs64CallConv 6 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 2 2 6 0 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id)
    (shallowCloneVecPre heap lseAddr dqLse lseFlag sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail)
    (fun _ _ => shallowCloneVecPost pl heap block lseAddr dqLse lseFlag sretPtr dataPtr origPtr ptr off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, shallowCloneVecSpec]; exact Entails.rfl)
    (fun rb rb' => by simp only [shallowCloneVecSpec]; exact Entails.rfl)
    hOk hCc

theorem promotable_odd_clone_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal ptr sretPtr : BitVec 64) (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
      (promotableCloneInlineSpec false pl heap block lseAddr dqLse lseFlag
        dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_promotable_odd_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cSh := mkShallowCallee (ccTable := bytesPromotableOddClone_ccTable) heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal dataVal ptr off len physAvail slotsAvail allocStackNeed
    (shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag sretPtr dataPtr dataVal dataVal ptr
      off len physAvail slotsAvail allocStackNeed hpl hctx hshim halloc hcas)
  refine abiCallOk_dead_sret 3 oddCloneCert [cSh] (32 + allocStackNeed) (80 + allocStackNeed)
    hcode (oddClone_liveVen hpl) (by dsimp only [oddCloneHints', markDeadHints, bytesPromotableOddClone_hints]; omega) (Nat.le_refl _)
    (by show ([2] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([2] : List SymId); decide)
    (calleeOk_cons 2 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId 0) 0 false rfl
      (by simp [cSh, mkShallowCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cSh, mkShallowCallee, Arm64ExtCallee.ofAbiCallOk, shallowCloneVecSpec]; omega)
      calleeOk_nil)
    (cloneInlinePre heap lseAddr dqLse lseFlag dataPtr dataVal dataVal ptr sretPtr off len physAvail slotsAvail)
    (fun _ _ => shallowCloneVecPost pl heap block lseAddr dqLse lseFlag sretPtr dataPtr dataVal ptr off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableCloneInlineSpec, cloneInlinePre, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableCloneInlineSpec, shallowCloneVecPost, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [cloneInlinePre]
          ipm enter as [hCtx, [pure hPre, hLse, hData, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hmod7 := bv_and7_eq_zero_of_mod8 hdal
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          ipm exit
          prog_inline; intro ab _; prog_enter; repeat prog_pure
          simp only [hmod7]; prog_steps
          simp only [bne_iff_ne, ne_eq, hb0, not_false_eq_true, ↓reduceIte]
          prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, shallowCloneVecPost]; sep_perm)

theorem promotable_even_clone_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal ptr sretPtr : BitVec 64) (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
      (promotableCloneInlineSpec true pl heap block lseAddr dqLse lseFlag
        dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_promotable_even_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let origPtr := dataVal &&& 0xfffffffffffffffe#64
  let cSh := mkShallowCallee (ccTable := bytesPromotableEvenClone_ccTable) heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed
    (shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag sretPtr dataPtr dataVal origPtr ptr
      off len physAvail slotsAvail allocStackNeed hpl hctx hshim halloc hcas)
  refine abiCallOk_dead_sret 3 evenCloneCert [cSh] (32 + allocStackNeed) (80 + allocStackNeed)
    hcode (evenClone_liveVen hpl) (by dsimp only [evenCloneHints', markDeadHints, bytesPromotableEvenClone_hints]; omega) (Nat.le_refl _)
    (by show ([2] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([2] : List SymId); decide)
    (calleeOk_cons 2 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId 0) 0 false rfl
      (by simp [cSh, mkShallowCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cSh, mkShallowCallee, Arm64ExtCallee.ofAbiCallOk, shallowCloneVecSpec]; omega)
      calleeOk_nil)
    (cloneInlinePre heap lseAddr dqLse lseFlag dataPtr dataVal origPtr ptr sretPtr off len physAvail slotsAvail)
    (fun _ _ => shallowCloneVecPost pl heap block lseAddr dqLse lseFlag sretPtr dataPtr origPtr ptr off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableCloneInlineSpec, cloneInlinePre, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableCloneInlineSpec, shallowCloneVecPost, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [cloneInlinePre]
          ipm enter as [hCtx, [pure hPre, hLse, hData, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hmod7 := bv_and7_eq_zero_of_mod8 hdal
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          ipm exit
          prog_inline; intro ab _; prog_enter; repeat prog_pure
          simp only [hmod7]; prog_steps
          simp only [bne_iff_ne, ne_eq, hb0, not_false_eq_true, ↓reduceIte]
          prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, shallowCloneVecPost]; sep_perm)

/-! ## 3. `promotable_{odd,even}_to_vec` (`KIND_VEC` & Unique `KIND_ARC`) -/

private def oddToVecHints' : Arm64AtomHints := markDeadHints [4] [0] bytesPromotableOddToVec_hints
private def oddToVecL1' : V4Fn := markDeadFn [4] bytesPromotableOddToVec_l1
private def oddToVecL2' : V4Fn := raiseL2 oddToVecL1'
private theorem oddToVecCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom
      bytesPromotableOddToVec_ccTable bytesPromotableOddToVec_cc oddToVecHints' oddToVecL1' oddToVecL2' :=
  mkDeadCert
private theorem oddToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom oddToVecHints' pl :=
  liveVen_of_allowed _ _ pl [0x3c, 0x58] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl; exact hpl.ven_odd_to_vec_shared; exact hpl.ven_odd_to_vec_memmove)

private def evenToVecHints' : Arm64AtomHints := markDeadHints [4] [0] bytesPromotableEvenToVec_hints
private def evenToVecL1' : V4Fn := markDeadFn [4] bytesPromotableEvenToVec_l1
private def evenToVecL2' : V4Fn := raiseL2 evenToVecL1'
private theorem evenToVecCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom
      bytesPromotableEvenToVec_ccTable bytesPromotableEvenToVec_cc evenToVecHints' evenToVecL1' evenToVecL2' :=
  mkDeadCert
private theorem evenToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom evenToVecHints' pl :=
  liveVen_of_allowed _ _ pl [0x38, 0x58] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl; exact hpl.ven_even_to_vec_shared; exact hpl.ven_even_to_vec_memmove)

private def toVecInlinePre (dataVal origPtr ptr sretPtr : BitVec 64)
    (bufBs : List (BitVec 8)) (off len : Nat) (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      ⌜a0 = dataVal ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
        dataVal.getLsbD 0 = true ∧ ptr = origPtr + BitVec.ofNat 64 off ∧
        bufBs.length = off + len ∧ off + len < 2 ^ 63 ∧ origPtr.toNat + bufBs.length ≤ 2 ^ 64 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsTo origPtr .full bufBs ∗ ptsToUninit sretPtr 24
  | _ => ⌜False⌝

private def toVecInlinePost (origPtr sretPtr : BitVec 64)
    (bufBs : List (BitVec 8)) (off len : Nat) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  let moved := (bufBs.drop off).take len ++ bufBs.drop len
  ptsTo origPtr .full moved ∗ VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 (off + len)) origPtr (BitVec.ofNat 64 len)

theorem promotable_odd_to_vec_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec dataVal bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
      (promotableToVecInlineSpec false dataVal ptr sretPtr bufBs off len) := by
  rw [hpl.sym_promotable_odd_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cMv := mkMemmoveCallee (ccTable := bytesPromotableOddToVec_ccTable) 1 2 (pl.symAddr "memmove") dataVal bufBs 0 off hmemmove
  refine abiCallOk_dead_sret 3 oddToVecCert [cMv] 0 48 hcode (oddToVec_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([1] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([1] : List SymId); decide)
    (calleeOk_cons 1 (.sym "memmove" false) 0 true rfl
      (by simp [cMv, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.le_refl _) (Nat.zero_le _) calleeOk_nil)
    (toVecInlinePre dataVal dataVal ptr sretPtr bufBs off len)
    (toVecInlinePost dataVal sretPtr bufBs off len)
    (fun rb => by simp only [aapcs64GprVals, promotableToVecInlineSpec, toVecInlinePre, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToVecInlineSpec, toVecInlinePost, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toVecInlinePre, toVecInlinePost]
          ipm enter as [hCtx, [pure hPre, hBuf, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
          ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          rw [add_sub_cancel_off a0 off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]; prog_steps
          prog_ext_call! => rMv
          · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
          ipm enter as [[pure _, hBuf'], hRest]; ipm exit
          rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
          prog_steps
          rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
          simp only [matchGprList, VecU8HeaderOwn, ptsToU64]; sep_perm)

theorem promotable_even_to_vec_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec (dataVal &&& 0xfffffffffffffffe#64) bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
      (promotableToVecInlineSpec true dataVal ptr sretPtr bufBs off len) := by
  rw [hpl.sym_promotable_even_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let origPtr := dataVal &&& 0xfffffffffffffffe#64
  let cMv := mkMemmoveCallee (ccTable := bytesPromotableEvenToVec_ccTable) 1 2 (pl.symAddr "memmove") origPtr bufBs 0 off hmemmove
  refine abiCallOk_dead_sret 3 evenToVecCert [cMv] 0 48 hcode (evenToVec_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([1] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([1] : List SymId); decide)
    (calleeOk_cons 1 (.sym "memmove" false) 0 true rfl
      (by simp [cMv, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.le_refl _) (Nat.zero_le _) calleeOk_nil)
    (toVecInlinePre dataVal origPtr ptr sretPtr bufBs off len)
    (toVecInlinePost origPtr sretPtr bufBs off len)
    (fun rb => by simp only [aapcs64GprVals, promotableToVecInlineSpec, toVecInlinePre, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToVecInlineSpec, toVecInlinePost, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toVecInlinePre, toVecInlinePost]
          ipm enter as [hCtx, [pure hPre, hBuf, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
          ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          rw [add_sub_cancel_off origPtr off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]; prog_steps
          prog_ext_call! => rMv
          · rw [hlen_toNat]; exact ⟨by simp [origPtr], rfl, by omega, by omega, by omega, horig_bnd⟩
          ipm enter as [[pure _, hBuf'], hRest]; ipm exit
          rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
          prog_steps
          rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
          simp only [matchGprList, VecU8HeaderOwn, ptsToU64]; sep_perm)

@[expose] def sharedToVecImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗ ptsTo bufPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsTo bufPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToVecPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2, a3] =>
      let cap := bufBs.length
      ⌜a0 = sretPtr ∧ a1 = sharedPtr ∧ a2 = ptr ∧ a3 = BitVec.ofNat 64 len ∧
        sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
      block sharedPtr 24 ∗ ptsTo bufPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def sharedToVecPost (heap : Nat → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr bufPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail : Nat) : SepProp :=
  let cap := bufBs.length
  let moved := (bufBs.drop off).take len ++ bufBs.drop len
  ptsToU8 lseAddr dqLse lseFlag ∗ ptsTo bufPtr .full moved ∗
  VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
  heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToVecHints' : Arm64AtomHints :=
  let h := markDeadHints [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [] bytesSharedToVecImpl_hints
  { h with
    maxCalleeStack := 81
    callees := h.callees.map fun c => if c.sym == 1 then { c with stackNeed := 81 } else c }
private def sharedToVecL1' : V4Fn := markDeadFn [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] bytesSharedToVecImpl_l1
private def sharedToVecL2' : V4Fn := raiseL2 sharedToVecL1'
private theorem sharedToVecCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
      bytesSharedToVecImpl_ccTable (aapcs64CallConv 4 1 0 0 false) sharedToVecHints' sharedToVecL1' sharedToVecL2' :=
  mkDeadCert
private theorem sharedToVec_dealloc_stack :
    sharedToVecHints'.callees.all (fun d => d.sym != 1 || !decide (d.stackNeed ≤ frameChunksTopNonAllocaBytes sharedToVecHints'.chunks)) = true := by
  decide +kernel
private theorem sharedToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom sharedToVecHints' pl :=
  liveVen_of_allowed _ _ pl [0x34, 0x50, 0x60] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact hpl.ven_shared_to_vec_cas
    · exact hpl.ven_shared_to_vec_dealloc1
    · exact hpl.ven_shared_to_vec_memmove)

theorem shared_to_vec_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cCas := mkCasCallee (ccTable := bytesSharedToVecImpl_ccTable) 0 1 (pl.symAddr cas8AcqRelSym) lseAddr dqLse lseFlag 1#64 hcas
  let cDealloc := mkDeallocCallee (ccTable := bytesSharedToVecImpl_ccTable) 1 1 1 (pl.symAddr rustDeallocSym)
    heap block sharedPtr 24 physAvail slotsAvail freeStackNeed hdealloc
  let cMv := mkMemmoveCallee (ccTable := bytesSharedToVecImpl_ccTable) 2 1 (pl.symAddr "memmove") bufPtr bufBs 0 off hmemmove
  refine abiCallOk_dead_gpr 4 1 sharedToVecCert [cCas, cDealloc, cMv] freeStackNeed (80 + freeStackNeed)
    hcode (sharedToVec_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([0, 1, 2] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0, 1, 2] : List SymId); decide)
    (calleeOk_cons 0 (.sym cas8AcqRelSym false) 0 true rfl
      (by simp [cCas, mkCasCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.zero_le _) (Nat.zero_le _)
      (calleeOk_cons 1 (.sym rustDeallocSym false) 0 true rfl
        (by simp [cDealloc, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.le_refl _)
        (by dsimp only [cDealloc, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, freeBlockBudgetSpec]; omega)
        (calleeOk_cons 2 (.sym "memmove" false) 0 true rfl
          (by simp [cMv, mkMemmoveCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.zero_le _) (Nat.zero_le _)
          calleeOk_nil)))
    (Or.inr fun c hc d hd heq _ hle => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Nat.zero_le _
      · have h1 := List.all_eq_true.mp sharedToVec_dealloc_stack d hd
        have hd1 : d.sym = 1 := heq
        simp [hd1, hle] at h1
      · exact Nat.zero_le _)
    (sharedToVecPre heap block lseAddr dqLse lseFlag sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail)
    (fun _ _ => sharedToVecPost heap lseAddr dqLse lseFlag sretPtr bufPtr bufBs off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, sharedToVecImplUniqueSpec, sharedToVecPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [sharedToVecImplUniqueSpec, sharedToVecPost]; exact Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2, a3] =>
          dsimp only [sharedToVecPre, sharedToVecPost]
          ipm enter as [hCtx, [pure hPre, hLse, hHdr, hBlk, hMem, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
          subst hx0 hx1 hx2 hx3 hptr
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          ipm ctx unfold [BytesSharedHeaderOwn]
          ipm have [hBufP, hCapP, hRcP] from hyp hHdr
          ipm exit
          prog_inline; intro ab _; prog_steps
          prog_ext_call! => rCas
          ipm enter as [[pure hrCas, hLse', hRc'], [hEmp, [[[[[hCtx, hBlk], hMem], hSret], hHeap], hBufP], hCapP], hAlloca]
          subst hrCas; simp only [beq_self_eq_true, ↓reduceIte] at *
          ipm exit
          prog_steps
          ipm enter as [hEmp0, [[[[[[[[[hLse', hRc'], hEmp1], hCtx], hBlk], hMem], hSret], hHeap], hBufP], hCapP], hAlloca]
          ipm update hU24 consuming [hBufP, hCapP, hRc'] by
            bytesSharedHeader_to_uninit24 a1 bufPtr (BitVec.ofNat 64 bufBs.length) 0#64
          ipm exit
          prog_ext_call! => rDealloc
          prog_steps
          prog_ext_call! => rMv
          · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, hle, by omega, hbuf_bnd⟩
          ipm enter as [[pure _, hMem'], hRest]; ipm exit
          rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
          prog_steps; prog_reclaim
          rw [BitVec.add_assoc a0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
          simp only [matchGprList, VecU8HeaderOwn, ptsToU64]; sep_perm)

private def toVecArcPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail : Nat) (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      let cap := bufBs.length
      ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
        sharedPtr ≠ 0#64 ∧ sharedPtr.getLsbD 0 = false ∧
        sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
      block sharedPtr 24 ∗ ptsTo bufPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def mkSharedToVecCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hOk : AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed))
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 4 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 4 0 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id)
    (sharedToVecPre heap block lseAddr dqLse lseFlag sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail)
    (fun _ _ => sharedToVecPost heap lseAddr dqLse lseFlag sretPtr bufPtr bufBs off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, sharedToVecImplUniqueSpec, sharedToVecPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [sharedToVecImplUniqueSpec, sharedToVecPost]; exact Entails.rfl)
    hOk hCc

theorem promotable_odd_to_vec_arc_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
      (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cImpl := mkSharedToVecCallee (ccTable := bytesPromotableOddToVec_ccTable) heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag sretPtr sharedPtr bufPtr ptr bufBs
      off len physAvail slotsAvail freeStackNeed hpl hctx hcas hdealloc hmemmove)
  refine abiCallOk_dead_sret 3 oddToVecCert [cImpl] (32 + freeStackNeed) (80 + freeStackNeed)
    hcode (oddToVec_liveVen hpl) (by dsimp only [oddToVecHints', markDeadHints, bytesPromotableOddToVec_hints]; omega) (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId 0) 0 false rfl
      (by simp [cImpl, mkSharedToVecCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cImpl, mkSharedToVecCallee, Arm64ExtCallee.ofAbiCallOk, sharedToVecImplUniqueSpec]; omega)
      calleeOk_nil)
    (toVecArcPre heap block lseAddr dqLse lseFlag sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail)
    (fun _ _ => sharedToVecPost heap lseAddr dqLse lseFlag sretPtr bufPtr bufBs off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableToVecArcUniqueSpec, toVecArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToVecArcUniqueSpec, sharedToVecPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toVecArcPre]
          ipm enter as [hCtx, [pure hPre, hLse, hHdr, hBlk, hMem, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
          subst hx0 hx1 hx2 hx8 hptr; have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0; ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, sharedToVecPost]; sep_perm)

theorem promotable_even_to_vec_arc_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
      (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cImpl := mkSharedToVecCallee (ccTable := bytesPromotableEvenToVec_ccTable) heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag sretPtr sharedPtr bufPtr ptr bufBs
      off len physAvail slotsAvail freeStackNeed hpl hctx hcas hdealloc hmemmove)
  refine abiCallOk_dead_sret 3 evenToVecCert [cImpl] (32 + freeStackNeed) (80 + freeStackNeed)
    hcode (evenToVec_liveVen hpl) (by dsimp only [evenToVecHints', markDeadHints, bytesPromotableEvenToVec_hints]; omega) (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId 0) 0 false rfl
      (by simp [cImpl, mkSharedToVecCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cImpl, mkSharedToVecCallee, Arm64ExtCallee.ofAbiCallOk, sharedToVecImplUniqueSpec]; omega)
      calleeOk_nil)
    (toVecArcPre heap block lseAddr dqLse lseFlag sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail)
    (fun _ _ => sharedToVecPost heap lseAddr dqLse lseFlag sretPtr bufPtr bufBs off len physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableToVecArcUniqueSpec, toVecArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToVecArcUniqueSpec, sharedToVecPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toVecArcPre]
          ipm enter as [hCtx, [pure hPre, hLse, hHdr, hBlk, hMem, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
          subst hx0 hx1 hx2 hx8 hptr; have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0; ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, sharedToVecPost]; sep_perm)

/-! ## 4. `promotable_{odd,even}_to_mut` (`KIND_VEC` & Unique `KIND_ARC`) -/

private def oddToMutHints' : Arm64AtomHints := markDeadHints [7, 8, 11, 12] [0] bytesPromotableOddToMut_hints
private def oddToMutL1' : V4Fn := markDeadFn [7, 8, 11, 12] bytesPromotableOddToMut_l1
private def oddToMutL2' : V4Fn := raiseL2 oddToMutL1'
private theorem oddToMutCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom
      bytesPromotableOddToMut_ccTable bytesPromotableOddToMut_cc oddToMutHints' oddToMutL1' oddToMutL2' :=
  mkDeadCert
private theorem oddToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom oddToMutHints' pl :=
  liveVen_of_allowed _ _ pl [0x40] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl; exact hpl.ven_odd_to_mut_shared)

private def evenToMutHints' : Arm64AtomHints := markDeadHints [7, 8, 11, 12] [0] bytesPromotableEvenToMut_hints
private def evenToMutL1' : V4Fn := markDeadFn [7, 8, 11, 12] bytesPromotableEvenToMut_l1
private def evenToMutL2' : V4Fn := raiseL2 evenToMutL1'
private theorem evenToMutCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom
      bytesPromotableEvenToMut_ccTable bytesPromotableEvenToMut_cc evenToMutHints' evenToMutL1' evenToMutL2' :=
  mkDeadCert
private theorem evenToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom evenToMutHints' pl :=
  liveVen_of_allowed _ _ pl [0x3c] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl; exact hpl.ven_even_to_mut_shared)

private def toMutInlinePre (dataVal origPtr ptr sretPtr : BitVec 64) (off len : Nat)
    (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      let cap := off + len
      ⌜a0 = dataVal ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
        dataVal.getLsbD 0 = true ∧ ptr = origPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
        origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 32
  | _ => ⌜False⌝

private def toMutInlinePost (ptr sretPtr : BitVec 64) (off len : Nat)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  let capBv := BitVec.ofNat 64 (off + len)
  let lenBv := BitVec.ofNat 64 len
  BytesMutValOwn sretPtr ptr lenBv lenBv (bytesMutInlineData (BitVec.ofNat 64 off) capBv)

private theorem csel_sub_ge_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then 0#64
      else BitVec.ofNat 64 a - BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have hult : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega
  simp [hult, bv_sub_ofNat_eq hle ha]

theorem promotable_odd_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
      (promotableToMutInlineSpec false dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_odd_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  refine abiCallOk_dead_sret 3 oddToMutCert [] 0 64 hcode (oddToMut_liveVen hpl) rfl (Nat.le_refl _)
    List.nodup_nil List.not_mem_nil calleeOk_nil
    (toMutInlinePre dataVal dataVal ptr sretPtr off len) (toMutInlinePost ptr sretPtr off len)
    (fun rb => by simp only [aapcs64GprVals, promotableToMutInlineSpec, toMutInlinePre, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToMutInlineSpec, toMutInlinePost, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toMutInlinePre, toMutInlinePost]
          ipm enter as [hCtx, [pure hPre, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
          ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          rw [add_sub_cancel_off a0 off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]; prog_steps
          by_cases hoff0 : off = 0
          · subst hoff0; simp only [Nat.zero_add] at *
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
            prog_branch_grind; prog_steps
            rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps
            rw [BitVec.add_assoc s0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, ptsToU64]
            rw [inline_data_repr_eq, inline_data_zero_off_eq]; sep_perm
          · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := a0) (Nat.pos_of_ne_zero hoff0) (by omega)
            have hlsr59 := lsr59_zero_of_lt hoff59
            prog_branch_grind; prog_steps; rw [hlsr59]; prog_branch_grind; prog_steps
            rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps
            rw [BitVec.add_assoc s0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, bytesMutInlineData, ptsToU64]
            rw [inline_data_repr_eq, csel_sub_ge_eq (a := off + len) (b := off) (by omega) hcap64, Nat.add_sub_cancel_left]
            sep_perm)

theorem promotable_even_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
      (promotableToMutInlineSpec true dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_even_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let origPtr := dataVal &&& 0xfffffffffffffffe#64
  refine abiCallOk_dead_sret 3 evenToMutCert [] 0 64 hcode (evenToMut_liveVen hpl) rfl (Nat.le_refl _)
    List.nodup_nil List.not_mem_nil calleeOk_nil
    (toMutInlinePre dataVal origPtr ptr sretPtr off len) (toMutInlinePost ptr sretPtr off len)
    (fun rb => by simp only [aapcs64GprVals, promotableToMutInlineSpec, toMutInlinePre, ↓reduceIte]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToMutInlineSpec, toMutInlinePost, ↓reduceIte]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toMutInlinePre, toMutInlinePost]
          ipm enter as [hCtx, [pure hPre, hSret]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩
          subst hx0 hx1 hx2 hx8 hptr
          have hb0 := bv_and_one_ne_zero_of_lsb_true hbit0
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
          ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          rw [add_sub_cancel_off origPtr off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]; prog_steps
          by_cases hoff0 : off = 0
          · subst hoff0; simp only [Nat.zero_add] at *
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
            prog_branch_grind; prog_steps
            rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps
            rw [BitVec.add_assoc s0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, ptsToU64]
            rw [inline_data_repr_eq, inline_data_zero_off_eq]; sep_perm
          · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := origPtr) (Nat.pos_of_ne_zero hoff0) (by omega)
            have hlsr59 := lsr59_zero_of_lt hoff59
            prog_branch_grind; prog_steps; rw [hlsr59]; prog_branch_grind; prog_steps
            rw [BitVec.add_assoc s0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps
            rw [BitVec.add_assoc s0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, bytesMutInlineData, ptsToU64]
            rw [inline_data_repr_eq, csel_sub_ge_eq (a := off + len) (b := off) (by omega) hcap64, Nat.add_sub_cancel_left]
            sep_perm)

@[expose] def sharedToMutImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToMutPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (off len cap physAvail slotsAvail : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2, a3] =>
      ⌜a0 = sretPtr ∧ a1 = sharedPtr ∧ a2 = ptr ∧ a3 = BitVec.ofNat 64 len ∧
        sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
        off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
      block sharedPtr 24 ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def sharedToMutPost (heap : Nat → Nat → SepProp)
    (sretPtr ptr : BitVec 64) (off len cap physAvail slotsAvail : Nat) : SepProp :=
  BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
    (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
  heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToMutDead : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24]
private def sharedToMutHints' : Arm64AtomHints := markDeadHints sharedToMutDead [] bytesSharedToMutImpl_hints
private def sharedToMutL1' : V4Fn := markDeadFn sharedToMutDead bytesSharedToMutImpl_l1
private def sharedToMutL2' : V4Fn := raiseL2 sharedToMutL1'
private theorem sharedToMutCert :
    DeadAtomCert rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
      bytesSharedToMutImpl_ccTable (aapcs64CallConv 4 0 0 0 false) sharedToMutHints' sharedToMutL1' sharedToMutL2' :=
  mkDeadCert
private theorem sharedToMut_noJump26 :
    sharedToMutHints'.callees.all (fun d => !([0] : List SymId).contains d.sym || !arm64CalleeHasJump26 rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom d) = true := by
  decide +kernel
private theorem sharedToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom sharedToMutHints' pl :=
  liveVen_of_allowed _ _ pl [0x48] (by decide +kernel) (by
    intro off ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl; exact hpl.ven_shared_to_mut_dealloc1)

theorem shared_to_mut_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
        off len cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cDealloc := mkDeallocCallee (ccTable := bytesSharedToMutImpl_ccTable) 0 1 0 (pl.symAddr rustDeallocSym)
    heap block sharedPtr 24 physAvail slotsAvail freeStackNeed hdealloc
  refine abiCallOk_dead_gpr 4 0 sharedToMutCert [cDealloc] freeStackNeed (80 + freeStackNeed)
    hcode (sharedToMut_liveVen hpl) rfl (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.sym rustDeallocSym false) 0 true rfl
      (by simp [cDealloc, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk]) (fun _ => Nat.le_refl _)
      (by dsimp only [cDealloc, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, freeBlockBudgetSpec]; omega)
      calleeOk_nil)
    (Or.inr fun c hc d hd heq hj _ => by
      have h1 := List.all_eq_true.mp sharedToMut_noJump26 d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      have hd0 : d.sym = 0 := heq
      simp [hd0, hj] at h1)
    (sharedToMutPre heap block sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail)
    (fun _ _ => sharedToMutPost heap sretPtr ptr off len cap physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, sharedToMutImplUniqueSpec, sharedToMutPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [sharedToMutImplUniqueSpec, sharedToMutPost]; exact Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2, a3] =>
          dsimp only [sharedToMutPre, sharedToMutPost]
          ipm enter as [hCtx, [pure hPre, hHdr, hBlk, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
          subst hx0 hx1 hx2 hx3 hptr
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hmod7 := bv_and7_eq_zero_of_mod8 hal16
          have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
          ipm ctx unfold [BytesSharedHeaderOwn]
          ipm have [hBufP, hCapP, hRcP] from hyp hHdr
          ipm exit
          prog_inline; intro ab _; prog_enter; repeat prog_pure
          simp only [hmod7]; prog_steps
          ipm enter as [[hEmp, [[[[[hCtx, hBlk], hSret], hHeap], hBufP], hCapP], hRcP], hAlloca]
          ipm update hU24 consuming [hBufP, hCapP, hRcP] by
            bytesSharedHeader_to_uninit24 a1 bufPtr (BitVec.ofNat 64 cap) 1#64
          ipm exit
          prog_ext_call! => _
          prog_steps; rw [add_sub_cancel_off bufPtr off]
          simp only [bv_addU_ovf_false_of_lt hnc, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_ofNat_eq off len]; prog_steps
          by_cases hoff0 : off = 0
          · subst hoff0; simp only [Nat.zero_add, Nat.sub_zero] at *
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
            prog_branch_grind; prog_steps
            rw [BitVec.add_assoc a0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps; prog_reclaim
            rw [BitVec.add_assoc a0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, ptsToU64]
            rw [inline_data_repr_eq, inline_data_zero_off_eq]; sep_perm
          · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := bufPtr) (Nat.pos_of_ne_zero hoff0) (by omega)
            have hlsr59 := lsr59_zero_of_lt hoff59
            have hge_cap : BitVec.ofNat 64 cap ≥ BitVec.ofNat 64 off := by
              change BitVec.ofNat 64 off ≤ BitVec.ofNat 64 cap
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64]; omega
            prog_branch_grind; prog_steps; rw [hlsr59]; prog_branch_grind; prog_steps
            prog_branch_grind; prog_steps
            rw [BitVec.add_assoc a0 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, show 32 - 8 - 8 = 16 from rfl]
            prog_steps; prog_reclaim
            rw [BitVec.add_assoc a0 16#64 8#64, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
            simp only [matchGprList, BytesMutValOwn, bytesMutInlineData, ptsToU64]
            rw [inline_data_repr_eq, bv_sub_ofNat_eq (a := cap) (b := off) (by omega) hcap64,
              csel_sub_ge_eq (a := off + len) (b := off) (by omega) (by omega), Nat.add_sub_cancel_left]
            sep_perm)

private def toMutArcPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (off len cap physAvail slotsAvail : Nat)
    (s0 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [a0, a1, a2] =>
      ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
        sharedPtr ≠ 0#64 ∧ sharedPtr.getLsbD 0 = false ∧
        sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
        off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
      block sharedPtr 24 ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def mkSharedToMutCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hOk : AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
        off len cap physAvail slotsAvail freeStackNeed))
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 4 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 4 0 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id)
    (sharedToMutPre heap block sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail)
    (fun _ _ => sharedToMutPost heap sretPtr ptr off len cap physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, sharedToMutImplUniqueSpec, sharedToMutPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [sharedToMutImplUniqueSpec, sharedToMutPost]; exact Entails.rfl)
    hOk hCc

theorem promotable_odd_to_mut_arc_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
      (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cImpl := mkSharedToMutCallee (ccTable := bytesPromotableOddToMut_ccTable) heap block
    sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
    (shared_to_mut_impl_unique_atom_ok heap block sretPtr sharedPtr bufPtr ptr
      off len cap physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  refine abiCallOk_dead_sret 3 oddToMutCert [cImpl] (16 + freeStackNeed) (80 + freeStackNeed)
    hcode (oddToMut_liveVen hpl) (by dsimp only [oddToMutHints', markDeadHints, bytesPromotableOddToMut_hints]; omega) (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId 0) 0 false rfl
      (by simp [cImpl, mkSharedToMutCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cImpl, mkSharedToMutCallee, Arm64ExtCallee.ofAbiCallOk, sharedToMutImplUniqueSpec]; omega)
      calleeOk_nil)
    (toMutArcPre heap block sharedPtr bufPtr ptr sretPtr off len cap physAvail slotsAvail)
    (fun _ _ => sharedToMutPost heap sretPtr ptr off len cap physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableToMutArcUniqueSpec, toMutArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToMutArcUniqueSpec, sharedToMutPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toMutArcPre]
          ipm enter as [hCtx, [pure hPre, hHdr, hBlk, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
          subst hx0 hx1 hx2 hx8 hptr; have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0; ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, sharedToMutPost]; sep_perm)

theorem promotable_even_to_mut_arc_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
      (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let cImpl := mkSharedToMutCallee (ccTable := bytesPromotableEvenToMut_ccTable) heap block
    sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
    (shared_to_mut_impl_unique_atom_ok heap block sretPtr sharedPtr bufPtr ptr
      off len cap physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  refine abiCallOk_dead_sret 3 evenToMutCert [cImpl] (16 + freeStackNeed) (80 + freeStackNeed)
    hcode (evenToMut_liveVen hpl) (by dsimp only [evenToMutHints', markDeadHints, bytesPromotableEvenToMut_hints]; omega) (Nat.le_refl _)
    (by show ([0] : List SymId).Nodup; decide) (by show (99 : SymId) ∉ ([0] : List SymId); decide)
    (calleeOk_cons 0 (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId 0) 0 false rfl
      (by simp [cImpl, mkSharedToMutCallee, Arm64ExtCallee.ofAbiCallOk]; rfl) (fun h => by cases h)
      (by dsimp only [cImpl, mkSharedToMutCallee, Arm64ExtCallee.ofAbiCallOk, sharedToMutImplUniqueSpec]; omega)
      calleeOk_nil)
    (toMutArcPre heap block sharedPtr bufPtr ptr sretPtr off len cap physAvail slotsAvail)
    (fun _ _ => sharedToMutPost heap sretPtr ptr off len cap physAvail slotsAvail)
    (fun rb => by simp only [aapcs64GprVals, promotableToMutArcUniqueSpec, toMutArcPre]; exact Entails.rfl)
    (fun rb rb' => by simp only [promotableToMutArcUniqueSpec, sharedToMutPost]; exact Entails.rfl)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          dsimp only [toMutArcPre]
          ipm enter as [hCtx, [pure hPre, hHdr, hBlk, hSret, hHeap]]
          rcases hPre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
          subst hx0 hx1 hx2 hx8 hptr; have hb0 := bv_and_one_eq_zero_of_lsb_false hbit0; ipm exit
          prog_inline; intro ab _; prog_steps; prog_branch_grind; prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList, sharedToMutPost]; sep_perm)

end LibsignalBinary.Proofs.Wire.BytesPromotableCow
