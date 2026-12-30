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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.WireV5BytesStaticCloneDecomp
import GeneratedLean.VDec.WireV5BytesStaticDropDecomp
import GeneratedLean.VDec.WireV5BytesStaticIsUniqueDecomp
import GeneratedLean.VDec.WireV5BytesSharedIsUniqueDecomp
import GeneratedLean.VDec.WireV5BytesSharedCloneDecomp
import GeneratedLean.VDec.WireV5BytesSharedDropDecomp
import GeneratedLean.VDec.WireV5BytesSharedToVecDecomp
import GeneratedLean.VDec.WireV5BytesSharedToVecImplDecomp
import GeneratedLean.VDec.WireV5BytesSharedToMutDecomp
import GeneratedLean.VDec.WireV5BytesSharedToMutImplDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# Internal `STATIC_VTABLE` & `bytes::SHARED_VTABLE` Proofs (`Wire.WireBytesVtableInternal`)

Proves the 2 internal `.rodata` vtable realization theorems and 11 function contracts across all 8
internal slot functions of `STATIC_VTABLE` and `bytes::SHARED_VTABLE` in
`GeneratedLean.WireAtoms` (`LibsignalBinary`) using ProofLib V5.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.WireBytesVtableInternal

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk AbiFlavor MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  checkRODataRelocs roDataAtomLoaded_extract_abs64 roDataAtomLoaded_extract_sym_abs64
)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom AtomId TargetRef relocSiteAt)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noCallRelocs
  atomVeneersLoaded_of_relocs
)
open ProofLib.V4 (SymId CallConvId AllocaId CallConv CallConvTable Val V4Fn V4CallSpec)
open ProofLib.V4.L2 (raiseFn raiseFn_meta raiseFn_refines_term)
open ProofLib.Core.V5 (MidProg wpProgCall midAllocaRes)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith
  AtomLiveVeneersLoaded FrameChunk FrameChunksAbLayout
  arm64V4Arch aapcs64CallConv callConvToCallSig?
  checkArm64Atom fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee Arm64ExtSound Arm64ProgLinked matchGprList aapcs64GprVals
  arm64ProgLinked_midFn_ext abiCallOk_of_midFn_ext abiCallOk_of_wpProgCall_sret_first
  abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty
)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesStaticToVecSym bytesStaticToMutSym
  ldadd8RelSym ldadd8RelaxSym cas8AcqRelSym
  WireBytesPlacement WireBytesLoadedCtx bytesMutOrigCapRepr bytesMutInlineData
  BytesVtableSlotsLoaded StaticVtableLoaded BytesSharedVtableLoaded
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  staticCloneSpec staticIsUniqueSpec staticDropSpec
  sharedCloneSpec sharedToVecUniqueSpec sharedToVecSharedSpec
  sharedToMutUniqueSpec sharedToMutSharedSpec
  sharedIsUniqueSpec sharedDropDecSpec sharedDropLastSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  bytesSharedHeader_to_uninit24 shared_plus16_mod8 add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt
  sharedToVecImplUniqueSpec sharedToMutImplUniqueSpec
  shared_to_vec_impl_unique_atom_ok shared_to_mut_impl_unique_atom_ok
)
open GeneratedLean.VDec.WireV5BytesStaticCloneDecomp (
  bytesStaticClone_cc bytesStaticClone_ccTable bytesStaticClone_hints
  bytesStaticClone_l2 bytesStaticClone_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesStaticDropDecomp (
  bytesStaticDrop_cc bytesStaticDrop_ccTable bytesStaticDrop_hints
  bytesStaticDrop_l2 bytesStaticDrop_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesStaticIsUniqueDecomp (
  bytesStaticIsUnique_cc bytesStaticIsUnique_ccTable bytesStaticIsUnique_hints
  bytesStaticIsUnique_l2 bytesStaticIsUnique_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedIsUniqueDecomp (
  bytesSharedIsUnique_cc bytesSharedIsUnique_ccTable bytesSharedIsUnique_hints
  bytesSharedIsUnique_l2 bytesSharedIsUnique_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedCloneDecomp (
  bytesSharedClone_cc bytesSharedClone_ccTable bytesSharedClone_hints
  bytesSharedClone_l1
)
open GeneratedLean.VDec.WireV5BytesSharedDropDecomp (
  bytesSharedDrop_cc bytesSharedDrop_ccTable bytesSharedDrop_hints
  bytesSharedDrop_l1
)
open GeneratedLean.VDec.WireV5BytesSharedToVecDecomp (
  bytesSharedToVec_cc bytesSharedToVec_ccTable bytesSharedToVec_hints
  bytesSharedToVec_l2 bytesSharedToVec_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedToVecImplDecomp (
  bytesSharedToVecImpl_cc bytesSharedToVecImpl_ccTable bytesSharedToVecImpl_hints
  bytesSharedToVecImpl_l1
)
open GeneratedLean.VDec.WireV5BytesSharedToMutDecomp (
  bytesSharedToMut_cc bytesSharedToMut_ccTable bytesSharedToMut_hints
  bytesSharedToMut_l2 bytesSharedToMut_lowerSoundWith
)
open GeneratedLean.VDec.WireV5BytesSharedToMutImplDecomp (
  bytesSharedToMutImpl_cc bytesSharedToMutImpl_ccTable bytesSharedToMutImpl_hints
  bytesSharedToMutImpl_l1
)

/-! ## 0. Private V5 Certification, BitVec, & Callee Helpers -/

private theorem entails_emp {P : SepProp} : P ⊢ emp := by
  sep_cancel

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5 := by
  ipm enter as [pers hp]
  ipm goal split right []; · ipm goal apply by h1; ipm goal exact hp
  ipm goal split right []; · ipm goal apply by h2; ipm goal exact hp
  ipm goal split right []; · ipm goal apply by h3; ipm goal exact hp
  ipm goal split right []; · ipm goal apply by h4; ipm goal exact hp
  ipm goal apply by h5; ipm goal exact hp

private theorem bv_and7_eq_zero_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change x.toNat &&& 7 = 0
  have hand : x.toNat &&& 7 = x.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  omega

private theorem bv_and_sign_eq_zero_of_lsb63_false {x : BitVec 64} (h : x.getLsbD 63 = false) :
    (x &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · rw [h63, h]; rfl
  · have hmask : (0x8000000000000000#64).getLsbD i = false := by
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]; simp [show 63 ≠ i by omega]
    rw [hmask, Bool.and_false]

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) :
    ∀ k, ProofLib.V4.bvClz.go v k = countLeadingZeros.loop v k
  | 0 => rfl
  | k + 1 => by
      simp only [ProofLib.V4.bvClz.go, countLeadingZeros.loop]
      split
      · rfl
      · exact bvClz_go_eq v k

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = countLeadingZeros v :=
  bvClz_go_eq v n

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((if (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10))).ult 7#64 = true
      then 64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10)) else 7#64) <<< 2)) =
    bytesMutInlineData 0#64 cap := by
  have hclz : ProofLib.V4.bvClz (cap >>> 10) = countLeadingZeros (cap >>> 10) :=
    bvClz_eq_countLeadingZeros (cap >>> 10)
  dsimp only [bytesMutInlineData, bytesMutOrigCapRepr]
  rw [hclz]
  have hlt : ∀ a b : BitVec 64, (a.ult b = true) ↔ (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  have hsh0 : (0#64 : BitVec 64) <<< 5 = 0#64 := by decide
  simp only [hlt, hsh0, BitVec.add_zero, decide_eq_true_eq]

private theorem ptsToUninit_split3 (base : BitVec 64) :
    ptsToUninit base 24 ⊢
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 := by
  rw [show (24 : Nat) = 8 + 16 by omega, AtomSep.ptsToUninit_add (by omega)]
  rw [show (16 : Nat) = 8 + 8 by omega, AtomSep.ptsToUninit_add (by omega)]
  have ha : base + 8#64 + 8#64 = base + 16#64 := by bv_omega
  rw [ha]; sep_perm

private theorem ptsToUninit_split4 (base : BitVec 64) :
    ptsToUninit base 32 ⊢
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 := by
  rw [show (32 : Nat) = 8 + 24 by omega, AtomSep.ptsToUninit_add (by omega)]
  rw [show (24 : Nat) = 8 + 16 by omega, AtomSep.ptsToUninit_add (by omega)]
  rw [show (16 : Nat) = 8 + 8 by omega, AtomSep.ptsToUninit_add (by omega)]
  have ha1 : base + 8#64 + 8#64 = base + 16#64 := by bv_omega
  have ha2 : base + 8#64 + 8#64 + 8#64 = base + 24#64 := by bv_omega
  rw [ha2, ha1]; sep_perm

private theorem wpOps_assert_prog {A : ProofLib.V4.V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {cond : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (hTrue : (ProofLib.V4.envGet env cond).asBool = true)
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest env k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.assert cond :: rest) env k := by
  have h := @ProofLib.V4.Tactics.wpOps_assert_erased SepProp A envCtx cfg ab onExit cond rest env k P hTrue
  rw [hLog] at h
  exact h hCont

private theorem wpBlockTerm_unfold_sep {A : ProofLib.V4.V4Arch SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (lm : ProofLib.V4.LeakModel) (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : ProofLib.V4.BlockId) (args : List Val) :
    ProofLib.V4.wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
      (ProofLib.V4.wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args ⊢
    ProofLib.V4.wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args := by
  have h := ProofLib.V4.wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args
  rw [hLog] at h; exact h

private def patchDeadHints (deadIds : List Nat) (dropAlloca : Bool)
    (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with
    chunks := if dropAlloca then
        h.chunks.map fun c => match c with | .localAlloca _ sz => .pad sz | _ => c
      else h.chunks
    blocks := h.blocks.mapIdx fun i b =>
      if deadIds.contains i then { b with insnsLen := 0, dead := true } else b }

private def patchDeadFn (deadIds : List Nat) (dropAlloca : Bool) (fn : V4Fn) : V4Fn :=
  { fn with
    allocas := if dropAlloca then [] else fn.allocas
    blocks := fn.blocks.mapIdx fun i b =>
      if deadIds.contains i then { b with ops := [], term := .unreachable } else b }

private def raiseL2 (fn : V4Fn) : V4Fn :=
  raiseFn .erased fn {}

private theorem liveVeneers_of_allowed {ctx : SepProp} (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
      allowed.contains r.offset) = true := by decide +kernel)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine Entails.trans entails_emp ?_
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hl : hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
  simp only [hk, hl, Bool.not_true, Bool.false_or] at hall
  exact hnone r.offset (List.contains_iff_mem.mp hall)

private theorem lowerSound_liveVeneers_l2 {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn1 : V4Fn} {envCtx : Arm64EnvCtx}
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn1.cc = some cc := by decide +kernel)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn1 = false := by decide +kernel)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn1 = true := by decide +kernel)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoExtra : hints.dataRefs = [] ∧ hints.indCallees = [] ∧ hints.gotPairs = [] ∧
      hints.tlsDescRefs = [] ∧ hints.indCalls = [] ∧ hints.gotRefs = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧
      hints.tailAllocIndCallees = [] ∧ hints.jumpTablesExt = [] := by decide +kernel)
    (hTailTop :
      ProofLib.Arm64.V4.frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true := by
      first | exact Or.inl (by decide +kernel) | exact Or.inr (by decide +kernel))
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fn1 = true := by decide +kernel) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) (raiseL2 fn1) := by
  rcases hNoExtra with ⟨hDR, hIC, hGP, hTD, hICs, hGR, hTA, hIE, hTI, hJT⟩
  have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    ccTable cc hints fn1 envCtx maxCalleeStack calleeStack
    hcc hPres hNoTls hCode hVen hChk hStackLe hCalls
    (hDataRefs := by rw [hDR]; intro _ h; cases h)
    (hIndStackLe := by rw [hIC]; intro _ h; cases h)
    (hCallsInd := by rw [hIC]; intro _ _ _ _ _ h; cases h)
    (hGotPairs := by rw [hGP]; intro _ h; cases h)
    (hTlsDescRefs := by rw [hTD]; intro _ h; cases h)
    (hTailTop := hTailTop.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hIndCalls := by rw [hICs]; intro _ _ _ _ h; cases h)
    (hGotRefs := by rw [hGR]; intro _ h; cases h)
    (hSyms := hSyms)
    (hNoTailAlloc := by rw [hTA]; intro _ h; cases h)
    (hNoIndExt := by rw [hIE]; intro _ h; cases h)
    (hNoTailInd := hTI)
    (hJumpTablesExt := by rw [hJT]; intro _ h; cases h)
    (hNoStxr := hNoStxr)
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (raiseFn_meta .erased fn1 {}).2.2
    entails_emp
    (raiseFn_refines_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp) fn1 {}
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch emp)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo

private theorem symAddrOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {flavor : AbiFlavor}
    {entrySym : SymId} {entryAddr : BitVec 64} {extra : SymId → BitVec 64} :
    ∀ (cs : List (Arm64ExtCallee onExit ctx ccTable flavor)),
      entrySym ∉ cs.map (·.sym) →
      Arm64ExtCallee.symAddrOf entrySym entryAddr cs extra entrySym = entryAddr
  | [], _ => by simp [Arm64ExtCallee.symAddrOf]
  | c :: cs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (entrySym == c.sym) = false := beq_eq_false_iff_ne.mpr h.1
      simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact symAddrOf_entry_not_mem cs h.2

private theorem stackOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {flavor : AbiFlavor}
    {entrySym : SymId} {entryStack : Nat} :
    ∀ (cs : List (Arm64ExtCallee onExit ctx ccTable flavor)),
      entrySym ∉ cs.map (·.sym) →
      Arm64ExtCallee.stackOf entrySym entryStack cs entrySym = entryStack
  | [], _ => by simp [Arm64ExtCallee.stackOf]
  | c :: cs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (entrySym == c.sym) = false := beq_eq_false_iff_ne.mpr h.1
      simp only [Arm64ExtCallee.stackOf, List.foldr_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact stackOf_entry_not_mem cs h.2

private theorem abiCallOk_of_midFn_ext_sret_first_syms {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {cc : CallConv Arm64Loc} {entryAddr : BitVec 64} {abiSpec : AbiSpec}
    {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (entryStack : Nat) (extraSymAddr : SymId → BitVec 64)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack .sysv abPred fn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack .sysv = some (CallSig.sret nArgs entryStack .sysv) := by rfl)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack)
    preFn postFn hPre hPost hWp (by rw [hStEq]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_not_mem callees hSelfNotIn] using hRes

private def mkLdadd8Callee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag old0) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun xs => match xs with
      | [_, ptr] => ⌜ptr.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full old0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [delta, ptr], [rv] => ⌜rv = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full (old0 + delta)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [aarch64Ldadd8Spec]; sep_perm)
    (fun rb rb' => by
      simp only [aapcs64GprVals]; dsimp only [aarch64Ldadd8Spec]
      ipm enter as [pure h, hl, hptr]
      ipm goal split; · ipm goal pure; exact h.1
      ipm frame!)
    hOk hCc

private def mkCas8Callee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag old0) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (fun xs => match xs with
      | [_, _, ptr] => ⌜ptr.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full old0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [exp, des, ptr], [rv] =>
          ⌜rv = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗
          ptsToU64 ptr .full (if old0 == exp then des else old0)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [aarch64Cas8AcqRelSpec, VerifiedLibraries.RustStd.aarch64Cas8AcqSpec]; sep_perm)
    (fun rb rb' => by
      simp only [aapcs64GprVals]; dsimp only [aarch64Cas8AcqRelSpec, VerifiedLibraries.RustStd.aarch64Cas8AcqSpec]
      ipm enter as [pure h, hl, hptr]
      ipm goal split; · ipm goal pure; exact h.1
      ipm frame!)
    hOk hCc

private def mkShimCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx rustNoAllocShimSpec .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0 addr
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkAllocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun xs => match xs with
      | [sz, al] =>
          let req := sz.toNat; let align := al.toNat
          ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
            mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [ptr] =>
          let req := sz.toNat
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗ block ptr req ∗
          heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [rdlAllocSpec]; sep_perm)
    (fun rb rb' => by simp only [aapcs64GprVals]; dsimp only [rdlAllocSpec]; sep_perm)
    hOk hCc

private def mkMemcpyCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (hOk : AbiCallOk onExit addr ctx (memcpyUninitSpec dqSrc bs) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (fun xs => match xs with
      | [dst, src, len] =>
          ⌜bs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst len.toNat ∗ ptsTo src dqSrc bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [rv] => ptsTo dst .full bs ∗ ptsTo src dqSrc bs ∗ ⌜rv = dst⌝
      | _, _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [memcpyUninitSpec]; sep_perm)
    (fun rb rb' => by simp only [aapcs64GprVals]; dsimp only [memcpyUninitSpec]; sep_perm)
    hOk hCc

/-! ## 1. `.rodata` Atom Relocation Helpers & Vtable Realization Theorems -/

private theorem roDataAtomLoaded_extract_atom_abs64 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (id : AtomId)
    (hok : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .atom id 0, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (pl.atomAddr id) := by
  have h := roDataAtomLoaded_extract_abs64 atom pl off (.atom id 0) 0 hok hrel
  have hr : pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rwa [hr] at h

theorem static_vtable_holds {pl : LinkPlacement} :
    WireBytesLoadedCtx pl ⊢ StaticVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold StaticVtableLoaded BytesVtableSlotsLoaded
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_atom_abs64 _ pl 0 rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 8 bytesStaticToVecSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 16 bytesStaticToMutSym)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 24 rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 32 rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id))

theorem bytes_shared_vtable_holds {pl : LinkPlacement} :
    WireBytesLoadedCtx pl ⊢ BytesSharedVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold BytesSharedVtableLoaded BytesVtableSlotsLoaded
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_atom_abs64 _ pl 0 rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 8 rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 16 rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 24 rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 32 rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id))

/-! ## 2. `STATIC_VTABLE` Internal Slot Proofs (`static_clone`, `static_is_unique`, `static_drop`) -/

theorem static_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr len sretPtr : BitVec 64)
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id) ctx
      (staticCloneSpec pl ptr len sretPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  let vtblAddr := pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id
  refine abiCallOk_of_midFn_ext_sret_first_syms (ccTable := bytesStaticClone_ccTable)
    99 0 3 bytesStaticClone_l2 [] 0 (fun _ => vtblAddr)
    (fun s0 xs => match xs with
      | [_, a1, a2] => ⌜a1 = ptr ∧ a2 = len ∧ s0 = sretPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ => BytesValOwn sretPtr vtblAddr ptr len 0#64)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [staticCloneSpec]; sep_perm)
    (fun _ _ => by dsimp only [staticCloneSpec]; sep_perm)
    (fun envCtx hSym _ _ _ =>
      bytesStaticClone_lowerSoundWith onExit pl ctx envCtx hcode hven
        (by
          intro d hd
          simp only [bytesStaticClone_hints, List.mem_singleton] at hd
          subst hd; rw [hSym]
          simp [Arm64ExtCallee.symAddrOf, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            vtblAddr, lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom]))
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hsret]]
          rcases hp with ⟨rfl, rfl, rfl, _⟩
          ipm have [u0, u8, u16, u24] consuming hsret by ptsToUninit_split4 s0
          v5_ipm_do prog_steps_block
          ipm exit
          dsimp only [matchGprList, BytesValOwn, ProofLib.Core.V5.progArch, arm64V4Arch,
            Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf, List.foldr, Arm64EnvCtx.empty,
            Val.encodeLE, ptsToU64]
          sep_perm)

theorem static_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id) ctx
      staticIsUniqueSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  refine abiCallOk_of_midFn_ext (ccTable := bytesStaticIsUnique_ccTable)
    99 0 0 1 bytesStaticIsUnique_l2 [] 0
    (fun _ => emp) (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => by simp only [aapcs64GprVals]; dsimp only [staticIsUniqueSpec]; exact Entails.rfl)
    (fun envCtx _ _ _ _ => bytesStaticIsUnique_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [] =>
          prog_inline; intro ab _; prog_enter; prog_steps_block
          dsimp only [matchGprList]; ipm enter; ipm goal pure; rfl)

theorem static_drop_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id) ctx
      staticDropSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  refine abiCallOk_of_midFn_ext (ccTable := bytesStaticDrop_ccTable)
    99 0 0 0 bytesStaticDrop_l2 [] 0
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ => bytesStaticDrop_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [] =>
          prog_inline; intro ab _; prog_enter; prog_steps_block
          dsimp only [matchGprList]; sep_perm)

/-! ## 3. `bytes::SHARED_VTABLE` `shared_is_unique`, `shared_clone`, and `shared_drop` -/

theorem shared_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id) ctx
      (sharedIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_noCallRelocs (by decide +kernel))
  refine abiCallOk_of_midFn_ext (ccTable := bytesSharedIsUnique_ccTable)
    99 0 1 1 bytesSharedIsUnique_l2 [] 0
    (fun xs => match xs with
      | [a0] =>
          ⌜a0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 16#64) dqRc refCnt
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
          ⌜r0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗
          ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 16#64) dqRc refCnt
      | _ => ⌜False⌝)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedIsUniqueSpec]; sep_perm)
    (fun rb rb' => by simp only [aapcs64GprVals]; dsimp only [sharedIsUniqueSpec]; sep_perm)
    (fun envCtx _ _ _ _ => bytesSharedIsUnique_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [a0] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hdata, hrc]]
          rcases hp with ⟨rfl, hdal, _, _⟩
          have hal7 := bv_and7_eq_zero_of_mod8 hdal
          v5_ipm_do (repeat prog_pure)
          v5_ipm_do (refine wpOps_assert_prog rfl ?_ ?_; · simp [ProofLib.V4.envGet, hal7])
          v5_ipm_do prog_steps
          dsimp only [matchGprList]
          ipm goal split; · ipm goal pure; by_cases h1 : refCnt = 1#64 <;> simp [h1]
          ipm frame!)

private def sharedCloneHints' : Arm64AtomHints :=
  patchDeadHints [2] false bytesSharedClone_hints

private def sharedCloneL1' : V4Fn :=
  patchDeadFn [2] false bytesSharedClone_l1

private def sharedCloneL2' : V4Fn :=
  raiseL2 sharedCloneL1'

private theorem sharedClone_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom
      bytesSharedClone_ccTable sharedCloneHints' sharedCloneL1' = true := by
  decide +kernel

private theorem sharedClone_noTls' : fnUsesTlsBase sharedCloneL1' = false := by
  decide +kernel

private def extraAddrOf (pl : LinkPlacement) (hints : Arm64AtomHints) (s : SymId) : BitVec 64 :=
  match hints.syms.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
      match hints.callees.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private theorem sharedClone_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom
      sharedCloneHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x28] (by decide +kernel) (fun off hoff => by
    simp only [List.mem_singleton] at hoff; subst hoff; exact hpl.ven_shared_clone_ldadd)

theorem shared_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id) ctx
      (sharedCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let vtblAddr := pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  let callees : List (Arm64ExtCallee onExit ctx bytesSharedClone_ccTable .sysv) :=
    [mkLdadd8Callee 0 1 (pl.symAddr ldadd8RelaxSym) lseAddr dqLse lseFlag refCnt hldadd]
  let extra := extraAddrOf pl sharedCloneHints'
  refine abiCallOk_of_midFn_ext_sret_first_syms (ccTable := bytesSharedClone_ccTable)
    (cc := bytesSharedClone_cc)
    99 0 3 sharedCloneL2' callees 48 extra
    (fun s0 xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = dataPtr ∧ a1 = ptr ∧ a2 = len ∧ s0 = sretPtr ∧
            dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
            refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
          ptsToU64 (sharedPtr + 16#64) .full refCnt ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 dataPtr dqData sharedPtr ∗
      ptsToU64 (sharedPtr + 16#64) .full (refCnt + 1#64) ∗
      BytesValOwn sretPtr vtblAddr ptr len sharedPtr)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedCloneSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedCloneSpec]; sep_perm)
    (fun envCtx hSym _ _ hEnvCalls =>
      lowerSound_liveVeneers_l2 (hints := sharedCloneHints') (fn1 := sharedCloneL1')
        0 (Arm64ExtCallee.stackOf 99 48 callees ·.sym)
        (by decide +kernel) (fun _ h => h) sharedClone_noTls'
        hcode (sharedClone_liveVen hpl) sharedClone_ok'
        (by intro d hd; simp only [sharedCloneHints', patchDeadHints, bytesSharedClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> simp [callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf, aarch64Ldadd8Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [sharedCloneHints', patchDeadHints, bytesSharedClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩ <;>
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, callees, mkLdadd8Callee,
              Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, extra, extraAddrOf,
              sharedCloneHints', patchDeadHints, bytesSharedClone_hints, ldadd8RelaxSym]))
        (by intro d hd
            simp only [sharedCloneHints', patchDeadHints, bytesSharedClone_hints, List.mem_singleton] at hd
            subst hd; rw [hSym]
            simp [Arm64ExtCallee.symAddrOf, callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk,
              extra, extraAddrOf, sharedCloneHints', patchDeadHints, bytesSharedClone_hints]))
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hlse, hdata, hrc, hsret]]
          rcases hp with ⟨rfl, rfl, rfl, rfl, _, hshal, hshbnd, href63, _⟩
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have href_b63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_toNat_lt href63)
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rv)
          ipm have pure hrv from hyp H; subst hrv
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          ipm have [u0, u8, u16, u24] consuming hsret by ptsToUninit_split4 s0
          v5_ipm_do prog_steps_block
          ipm exit
          dsimp only [matchGprList, BytesValOwn, ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch,
            Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf, List.foldr, Arm64EnvCtx.empty, Arm64EnvCtx.withCall,
            callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf,
            sharedCloneHints', patchDeadHints, bytesSharedClone_hints, List.find?,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase, Val.encodeLE, Val.as64, ptsToU64, vtblAddr,
            rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId]
          simp only [show (1 == 0) = false from rfl, show (1 == 99) = false from rfl,
            show (1 == 1) = true from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          sep_cancel)
    (hNodup := by dsimp only [callees, mkLdadd8Callee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, mkLdadd8Callee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

private def sharedDropHints' : Arm64AtomHints :=
  patchDeadHints [4] true bytesSharedDrop_hints

private def sharedDropL1' : V4Fn :=
  patchDeadFn [4] true bytesSharedDrop_l1

private def sharedDropL2' : V4Fn :=
  raiseL2 sharedDropL1'

private theorem sharedDrop_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom
      bytesSharedDrop_ccTable sharedDropHints' sharedDropL1' = true := by
  decide +kernel

private theorem sharedDrop_noTls' : fnUsesTlsBase sharedDropL1' = false := by
  decide +kernel

private theorem sharedDrop_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom
      sharedDropHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x20, 0x40, 0x5c] (by decide +kernel) (fun off hoff => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl
    · exact hpl.ven_shared_drop_ldadd
    · exact hpl.ven_shared_drop_dealloc1
    · exact hpl.ven_shared_drop_dealloc2)

theorem shared_drop_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
      (sharedDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let entryAddr := pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 99 then entryAddr
    else if s = 0 then pl.symAddr ldadd8RelSym
    else extraAddrOf pl sharedDropHints' s
  let stackOf : SymId → Nat := fun s => if s = 99 then 48 else 0
  let ldPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [_, ptr] => ⌜ptr.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full refCnt
    | _ => ⌜False⌝
  let ldPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs => match xs, rs with
    | [delta, ptr], [rv] => ⌜rv = refCnt⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full (refCnt + delta)
    | _, _ => ⌜False⌝
  let ext0 : Arm64EnvCtx :=
    { symAddr := symAddr, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := bytesSharedDrop_ccTable }
  let ext : Arm64EnvCtx := ext0.withCall 0 1 (mkV4GprSpec 1 2 1 ldPre ldPost)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)
      (arm64ExtSound_empty _ _ _)
      (by dsimp only [ext0]; decide) (by simp [stackOf, aarch64Ldadd8Spec])
      (fun rb => by simp only [aapcs64GprVals]; dsimp only [ldPre, aarch64Ldadd8Spec]; sep_perm)
      (fun rb rb' => by
        simp only [aapcs64GprVals]; dsimp only [ldPost, aarch64Ldadd8Spec]
        ipm enter as [pure h, hl, hptr]
        ipm goal split; · ipm goal pure; exact h.1
        ipm frame!)
      (by simpa [ext0, symAddr] using hldadd)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 99
        { fn := sharedDropL2', cc := 0, abPred := FrameChunksAbLayout sharedDropHints'.frameSize sharedDropHints'.chunks })
      ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := bytesSharedDrop_cc) (by dsimp only [ext, ext0, Arm64EnvCtx.withCall]; decide) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSound_liveVeneers_l2 (hints := sharedDropHints') (fn1 := sharedDropL1')
      0 (fun d => stackOf d.sym)
      (by decide +kernel) (fun _ h => h) sharedDrop_noTls'
      hcode (sharedDrop_liveVen hpl) sharedDrop_ok'
      (by intro d hd; simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> simp [stackOf])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩ <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext0, symAddr,
            extraAddrOf, sharedDropHints', patchDeadHints, bytesSharedDrop_hints, ldadd8RelSym]))
      (by intro d hd
          simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> rw [hSym] <;>
            simp [ext, ext0, symAddr, extraAddrOf, sharedDropHints', patchDeadHints, bytesSharedDrop_hints])
  refine abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 1) (nRets := 0)
    (by dsimp only [ext, ext0, Arm64EnvCtx.withCall]; decide) (by simp [stackOf, sharedDropDecSpec])
    (fun xs => match xs with
      | [a0] =>
          ⌜a0 = sharedPtr ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt
      | _ => ⌜False⌝)
    (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64))
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedDropDecSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedDropDecSpec]; sep_perm)
    (fun xs hLen => by
      match xs with
      | [a0] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hlse, hrc]]
          rcases hp with ⟨rfl, hal, hbnd, hrc_ne⟩
          have hal16 := shared_plus16_mod8 hal hbnd
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rv)
          ipm have pure hrv from hyp H; subst hrv
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_true
          v5_ipm_do prog_steps_block
          dsimp only [matchGprList]; rw [add_neg_one_eq_sub_one rv]; ipm frame!)

theorem shared_drop_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc1 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed))
    (hdealloc2 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24
        (physAvail + freePhysRefund cap) slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
      (sharedDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
        cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let entryAddr := pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 99 then entryAddr
    else if s = 0 then pl.symAddr ldadd8RelSym
    else if s = 1 then pl.symAddr rustDeallocSym
    else extraAddrOf pl sharedDropHints' s
  let stackOf : SymId → Nat := fun s =>
    if s = 99 then 48 + freeStackNeed else if s = 1 then freeStackNeed else 0
  let ldPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [_, ptr] => ⌜ptr.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full 1#64
    | _ => ⌜False⌝
  let ldPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs => match xs, rs with
    | [delta, ptr], [rv] => ⌜rv = 1#64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full (1#64 + delta)
    | _, _ => ⌜False⌝
  let d1Pre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [p, _, _] => ⌜p = bufPtr ∧ bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let d1Post : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    heap (physAvail + freePhysRefund cap) slotsAvail
  let d2Pre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [p, _, _] =>
        ⌜p = sharedPtr ∧ sharedPtr ≠ 0#64⌝ ∗ ptsToUninit sharedPtr 24 ∗ block sharedPtr 24 ∗
        heap (physAvail + freePhysRefund cap) slotsAvail
    | _ => ⌜False⌝
  let d2Post : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    heap (physAvail + freePhysRefund cap + freePhysRefund 24) slotsAvail
  let ext0 : Arm64EnvCtx :=
    { symAddr := symAddr, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, callConvs := bytesSharedDrop_ccTable }
  let ext1 := ext0.withCall 0 1 (mkV4GprSpec 1 2 1 ldPre ldPost)
  let ext2 := ext1.withCall 1 2 (mkV4GprSpec 2 3 0 d1Pre d1Post)
  let ext := ext2.withCall 1 2 (mkV4GprSpec 2 3 0 d2Pre d2Post)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64)
      (arm64ExtSound_empty _ _ _)
      (by dsimp only [ext0]; decide) (by simp [stackOf, aarch64Ldadd8Spec])
      (fun rb => by simp only [aapcs64GprVals]; dsimp only [ldPre, aarch64Ldadd8Spec]; sep_perm)
      (fun rb rb' => by
        simp only [aapcs64GprVals]; dsimp only [ldPost, aarch64Ldadd8Spec]
        ipm enter as [pure h, hl, hptr]
        ipm goal split; · ipm goal pure; exact h.1
        ipm frame!)
      (by simpa [ext0, symAddr] using hldadd)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (abiSpec := freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed) hExt1
      (by dsimp only [ext1, ext0, Arm64EnvCtx.withCall]; decide) (by simp [stackOf, freeBlockBudgetSpec])
      (fun rb => by simp only [aapcs64GprVals]; dsimp only [d1Pre, freeBlockBudgetSpec]; sep_perm)
      (fun _ _ => by dsimp only [d1Post, freeBlockBudgetSpec]; sep_perm)
      (by simpa [ext1, ext0, symAddr] using hdealloc1)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (abiSpec := freeBlockBudgetSpec heap block sharedPtr 24 (physAvail + freePhysRefund cap) slotsAvail freeStackNeed) hExt2
      (by dsimp only [ext2, ext1, ext0, Arm64EnvCtx.withCall]; decide) (by simp [stackOf, freeBlockBudgetSpec])
      (fun rb => by simp only [aapcs64GprVals]; dsimp only [d2Pre, freeBlockBudgetSpec]; sep_perm)
      (fun _ _ => by dsimp only [d2Post, freeBlockBudgetSpec]; sep_perm)
      (by simpa [ext2, ext1, ext0, symAddr] using hdealloc2)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 99
        { fn := sharedDropL2', cc := 0, abPred := FrameChunksAbLayout sharedDropHints'.frameSize sharedDropHints'.chunks })
      ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := bytesSharedDrop_cc) (by dsimp only [ext, ext2, ext1, ext0, Arm64EnvCtx.withCall]; decide) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSound_liveVeneers_l2 (hints := sharedDropHints') (fn1 := sharedDropL1')
      freeStackNeed (fun d => stackOf d.sym)
      (by decide +kernel) (fun _ h => h) sharedDrop_noTls'
      hcode (sharedDrop_liveVen hpl) sharedDrop_ok'
      (by intro d hd; simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> simp [stackOf])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩ <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext2, ext1, ext0, symAddr,
            extraAddrOf, sharedDropHints', patchDeadHints, bytesSharedDrop_hints, ldadd8RelSym, rustDeallocSym]))
      (by intro d hd
          simp only [sharedDropHints', patchDeadHints, bytesSharedDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> rw [hSym] <;>
            simp [ext, ext2, ext1, ext0, symAddr, extraAddrOf, sharedDropHints', patchDeadHints, bytesSharedDrop_hints])
  refine abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 1) (nRets := 0)
    (by dsimp only [ext, ext2, ext1, ext0, Arm64EnvCtx.withCall]; decide) (by simp [stackOf, sharedDropLastSpec])
    (fun xs => match xs with
      | [a0] =>
          ⌜a0 = sharedPtr ∧ sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
            bufPtr ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
          ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ block sharedPtr 24 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ heap (physAvail + freePhysRefund cap + freePhysRefund 24) slotsAvail)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedDropLastSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedDropLastSpec]; sep_perm)
    (fun xs hLen => by
      match xs with
      | [a0] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hlse, [hbuf, hcap, hrc], hbufu, hblk1, hblk2, hheap]]
          rcases hp with ⟨rfl, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩
          have hal16 := shared_plus16_mod8 hal hbnd
          have hal16_7 := bv_and7_eq_zero_of_mod8 hal16
          have hcap_b63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_lt hcap63)
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rv)
          ipm have pure hrv from hyp H; subst hrv
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_enter
          v5_ipm_do (repeat prog_pure)
          v5_ipm_do (refine wpOps_assert_prog rfl ?_ ?_; · simp [ProofLib.V4.envGet, hal16_7])
          v5_ipm_do prog_steps
          rw [ite_eq_right (by simp [hcap_b63])]
          v5_ipm_do prog_steps
          have hd1Call : ext.calls 1 2 (mkV4GprSpec 2 3 0 d1Pre d1Post) :=
            Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          v5_ipm_do (prog_ext_call! hd1Call => _)
          v5_ipm_do prog_steps_block
          ipm have h8_16 := combine [hcap, H21]
          ipm have hhdr := combine [hbuf, h8_16]
          ipm update hush consuming hhdr by
            bytesSharedHeader_to_uninit24 a0 bufPtr (BitVec.ofNat 64 cap) (1#64 + 0xffffffffffffffff#64)
          have hd2Call : ext.calls 1 2 (mkV4GprSpec 2 3 0 d2Pre d2Post) :=
            Or.inl ⟨rfl, rfl, rfl⟩
          v5_ipm_do (prog_ext_call! hd2Call => _)
          dsimp only [matchGprList]; ipm frame!)

/-! ## 4. `bytes::SHARED_VTABLE` `shared_to_vec` & `shared_to_mut` (Unique & Shared COW) -/

private theorem shared_sret_tail_wrap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {wrapAtom implAtom : CodeAtom} {hints : Arm64AtomHints} {fn : V4Fn}
    {wrapSpec implSpec : AbiSpec}
    (preFn : BitVec 64 → List (BitVec 64) → SepProp) (postFn : SepProp)
    (_hcode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (_hven : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (himpl : AbiCallOk onExit (pl.atomAddr implAtom.id) ctx implSpec .sysv)
    (hPreWrap : ∀ rb : MachineRegs, wrapSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals 3 rb))
    (hPreImpl : ∀ rb : MachineRegs, preFn rb.x0 [rb.x1, rb.x2, rb.x3] ⊢ implSpec.pre rb)
    (hPostImpl : ∀ rb rb' : MachineRegs, implSpec.post rb rb' ⊢ postFn)
    (hPostWrap : ∀ rb rb' : MachineRegs, postFn ⊢ wrapSpec.post rb rb')
    (hStack : implSpec.stackNeed ≤ wrapSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hEntryCc : ccTable.lookup 0 = some cc := by decide)
    (hCalleeCc : ccTable.lookup 1 = some (aapcs64CallConv 4 0 0 0 false) := by decide)
    (hSig : callConvToCallSig? cc implSpec.stackNeed .sysv = some (CallSig.sret 3 implSpec.stackNeed .sysv) := by rfl)
    (hLower : ∀ (envCtx : Arm64EnvCtx) (maxCS : Nat) (cs : Arm64AtomCalleeDesc → Nat),
      (∀ d ∈ hints.callees, cs d ≤ maxCS) →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (cs desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId sp →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp))) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr wrapAtom.id) ctx envCtx cc
        (0 + maxCS) .sysv (FrameChunksAbLayout 0 []) fn)
    (hCallees : hints.callees =
      [{ sym := 0, target := TargetRef.atom implAtom.id 0, addend := 0,
         ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }] := by decide)
    (hBody : fn.blocks[fn.entry]? = some
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops :=
          [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1],
           .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4],
           .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 7],
           .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 10]],
        term := .tailCall 0 1 [0, 2, 4, 6] } ∧ fn.allocas = [] := by decide) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx wrapSpec .sysv := by
  let callees : List (Arm64ExtCallee onExit ctx ccTable .sysv) :=
    [Arm64ExtCallee.ofAbiCallOk 0 1 4 0 (pl.atomAddr implAtom.id)
      (fun xs => match xs with | [s0, a0, a1, a2] => preFn s0 [a0, a1, a2] | _ => ⌜False⌝)
      (fun _ _ => postFn)
      (fun rb => by simp only [aapcs64GprVals]; exact hPreImpl rb)
      (fun rb rb' => hPostImpl rb rb')
      himpl hCalleeCc]
  refine abiCallOk_of_midFn_ext_sret_first_syms (ccTable := ccTable)
    99 0 3 fn callees implSpec.stackNeed (fun _ => 0#64)
    preFn (fun _ _ => postFn) hPreWrap hPostWrap
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := hLower envCtx implSpec.stackNeed (Arm64ExtCallee.stackOf 99 implSpec.stackNeed callees ·.sym)
        (by intro d hd; rw [hCallees] at hd; simp only [List.mem_singleton] at hd; subst hd
            simp [callees, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; rw [hCallees] at hd; simp only [List.mem_singleton] at hd; subst hd
          exact ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget],
            by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, callees,
              Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf]⟩))
      simpa [Nat.zero_add] using hL)
    (fun s0 xs hLen => by
      match xs with
      | [a0, a1, a2] =>
          prog_inline; intro ab _
          have halloc0 := hBody.2
          have hentry := hBody.1
          dsimp only [ProofLib.V4.wpFnTerm]
          refine Entails.trans ?_ (wpBlockTerm_unfold_sep rfl ..)
          dsimp only [ProofLib.V4.wpBlockStep]
          rw [hentry, halloc0]
          dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, List.map, List.reverse]
          refine Entails.trans (by rw [AtomSep.emp_sepConj]; exact Entails.refl _)
            (AtomSep.sepConj_mono
              (by dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, arm64V4Arch,
                    ProofLib.Arm64.V4.arm64EmitLeak]; exact Entails.refl _)
              ?_)
          ipm enter as [[_, hpre], _]
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => _)
          dsimp only [matchGprList]
          ipm exit
          refine Entails.trans ?_ (AtomSep.bupd_intro _)
          sep_perm)
    hEntryCc hSig hStack
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

theorem shared_to_vec_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
      (sharedToVecUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x10 := by
        have h := List.all_eq_true.mp (show rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.relocs.all
          (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x10) = true by decide +kernel) r hr
        rcases hkind with hk | hk <;> simp [hk] at h ⊢ <;> exact h
      rw [hoff]; exact hpl.ven_shared_to_vec_tail)
  let cap := bufBs.length
  refine shared_sret_tail_wrap (ccTable := bytesSharedToVec_ccTable) (cc := bytesSharedToVec_cc)
    (wrapAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom)
    (implAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom)
    (hints := bytesSharedToVec_hints) (fn := bytesSharedToVec_l2)
    (fun s0 xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
            sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
            ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
          block sharedPtr 24 ∗ ptsTo bufPtr .full bufBs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (ptsToU8 lseAddr dqLse lseFlag ∗ ptsTo bufPtr .full ((bufBs.drop off).take len ++ bufBs.drop len) ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
      heap (physAvail + freePhysRefund 24) slotsAvail)
    hcode hven
    (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
      sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
      hpl hctx hcas hdealloc hmemmove)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedToVecUniqueSpec]; sep_perm)
    (fun rb => by
      dsimp only [sharedToVecImplUniqueSpec]
      ipm enter as [pure hp, hrest]
      ipm goal split; · ipm goal pure; exact ⟨hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      ipm frame!)
    (fun _ _ => by dsimp only [sharedToVecImplUniqueSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedToVecUniqueSpec]; sep_perm)
    (hLower := fun envCtx maxCS cs hLe hCalls =>
      bytesSharedToVec_lowerSoundWith onExit pl ctx envCtx maxCS cs hcode hven hLe hCalls)

private def sharedImplCowSpec (sretSz : Nat) (sretPost : BitVec 64 → BitVec 64 → Nat → SepProp)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 n ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + sretSz ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr sretSz ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗ sretPost sretPtr newPtr n ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)

private def sharedToVecSharedDead : List Nat := [1, 6, 7, 8, 10, 11, 12]

private def sharedToVecSharedHints' : Arm64AtomHints :=
  patchDeadHints sharedToVecSharedDead true bytesSharedToVecImpl_hints

private def sharedToVecSharedL1' : V4Fn :=
  patchDeadFn sharedToVecSharedDead true bytesSharedToVecImpl_l1

private def sharedToVecSharedL2' : V4Fn :=
  raiseL2 sharedToVecSharedL1'

private theorem sharedToVecShared_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
      bytesSharedToVecImpl_ccTable sharedToVecSharedHints' sharedToVecSharedL1' = true := by
  decide +kernel

private theorem sharedToVecShared_noTls' : fnUsesTlsBase sharedToVecSharedL1' = false := by
  decide +kernel

private theorem sharedToVecShared_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
      sharedToVecSharedHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x34, 0x8c, 0x9c, 0xb0, 0xc4] (by decide +kernel) (fun off hoff => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_shared_to_vec_cas
    · exact hpl.ven_shared_to_vec_shim
    · exact hpl.ven_shared_to_vec_alloc
    · exact hpl.ven_shared_to_vec_memcpy
    · exact hpl.ven_shared_to_vec_ldadd1)

private theorem shared_to_vec_impl_shared_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag refCnt))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedImplCowSpec 24 (fun s p n => VecU8HeaderOwn s .full (BitVec.ofNat 64 n) p (BitVec.ofNat 64 n))
        heap block lseAddr dqLse lseFlag sretPtr sharedPtr ptr refCnt dqSrc bs
        physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let entryAddr := pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id
  let callees : List (Arm64ExtCallee onExit ctx bytesSharedToVecImpl_ccTable .sysv) :=
    [mkCas8Callee 0 1 (pl.symAddr cas8AcqRelSym) lseAddr dqLse lseFlag refCnt hcas,
     mkShimCallee 3 2 (pl.symAddr rustNoAllocShimSym) hshim,
     mkAllocCallee 4 3 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc,
     mkMemcpyCallee 5 1 (pl.symAddr "memcpy") dqSrc bs hmemcpy,
     mkLdadd8Callee 6 3 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd]
  let extra := extraAddrOf pl sharedToVecSharedHints'
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 99 0 sharedToVecSharedL2'
        (FrameChunksAbLayout sharedToVecSharedHints'.frameSize sharedToVecSharedHints'.chunks))
      (Arm64ExtCallee.envCtxOf 99 entryAddr callees extra)
      (Arm64ExtCallee.stackOf 99 (80 + allocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedToVecImpl_cc) (extraSymAddr := extra) (by decide)
      (by dsimp only [callees, mkCas8Callee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by dsimp only [callees, mkCas8Callee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            List.map, Arm64ExtCallee.ofAbiCallOk]; decide) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSound_liveVeneers_l2 (hints := sharedToVecSharedHints') (fn1 := sharedToVecSharedL1')
      allocStackNeed (fun d => Arm64ExtCallee.stackOf 99 (80 + allocStackNeed) callees d.sym)
      (by decide +kernel) (fun _ h => h) sharedToVecShared_noTls'
      hcode (sharedToVecShared_liveVen hpl) sharedToVecShared_ok'
      (by intro d hd
          simp only [sharedToVecSharedHints', patchDeadHints, bytesSharedToVecImpl_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [callees, mkCas8Callee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
              Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf, aarch64Cas8AcqRelSpec,
              VerifiedLibraries.RustStd.aarch64Cas8AcqSpec, rustNoAllocShimSpec, rdlAllocSpec,
              memcpyUninitSpec, aarch64Ldadd8Spec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [sharedToVecSharedHints', patchDeadHints, bytesSharedToVecImpl_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩ <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, callees,
            mkCas8Callee, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, extra, extraAddrOf,
            sharedToVecSharedHints', patchDeadHints, bytesSharedToVecImpl_hints,
            cas8AcqRelSym, rustNoAllocShimSym, rustAllocSym, ldadd8RelSym]))
      (by intro d hd
          simp only [sharedToVecSharedHints', patchDeadHints, bytesSharedToVecImpl_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> rw [hSym] <;>
            simp [Arm64ExtCallee.symAddrOf, callees, mkCas8Callee, mkShimCallee, mkAllocCallee,
              mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf,
              sharedToVecSharedHints', patchDeadHints, bytesSharedToVecImpl_hints])
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 1)
    (abiSpec := sharedImplCowSpec 24 (fun s p n => VecU8HeaderOwn s .full (BitVec.ofNat 64 n) p (BitVec.ofNat 64 n))
      heap block lseAddr dqLse lseFlag sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed)
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, callees, mkCas8Callee, mkShimCallee, mkAllocCallee,
          mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, sharedImplCowSpec])
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
          let n := bs.length
          ⌜a0 = sretPtr ∧ a1 = sharedPtr ∧ a2 = ptr ∧ a3 = BitVec.ofNat 64 n ∧
            sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
            1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
          ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      let n := bs.length
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
        ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
        VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
        heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedImplCowSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedImplCowSpec]; sep_perm)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2, a3] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [_, [pure hp, hlse, hrc, hsrc, hsret, hheap]]
          rcases hp with ⟨rfl, rfl, rfl, rfl, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret24, hphys, hslots⟩
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
          have hn_b63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_lt hn_lt63)
          have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hn_nz : BitVec.ofNat 64 bs.length ≠ 0#64 := by
            intro hz; have h := congrArg BitVec.toNat hz; rw [hn_toNat, BitVec.toNat_zero] at h; omega
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rcas)
          ipm have pure hrcas from hyp H; subst hrcas
          have hcas_val : (if rcas == 1#64 then 0#64 else rcas) = rcas := by
            rw [beq_eq_false_iff_ne.mpr hrc_ne]; rfl
          rw [hcas_val]
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_true
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => _)
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => newPtr)
          · rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by rw [show (1#64).toNat = 1 from rfl]; omega, hphys, hslots⟩
          ipm have pure hnew from hyp H
          rw [hn_toNat] at hnew
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          ipm have [u0, u8, u16] consuming hsret by ptsToUninit_split3 a0
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => _dst)
          ipm have hdst from hyp H
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rld)
          ipm ctx rename H to hs16
          ipm have pure hrld from hyp H; subst hrld
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_true
          v5_ipm_do prog_steps_block
          dsimp only [matchGprList, VecU8HeaderOwn]
          rw [hn_toNat, add_neg_one_eq_sub_one rld]
          ipm goal exists newPtr
          ipm goal split; · ipm goal pure; exact hnew
          ipm frame!)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, mkCas8Callee,
    mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk] using hRes

theorem shared_to_vec_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag refCnt))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
      (sharedToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x10 := by
        have h := List.all_eq_true.mp (show rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.relocs.all
          (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x10) = true by decide +kernel) r hr
        rcases hkind with hk | hk <;> simp [hk] at h ⊢ <;> exact h
      rw [hoff]; exact hpl.ven_shared_to_vec_tail)
  let n := bs.length
  refine shared_sret_tail_wrap (ccTable := bytesSharedToVec_ccTable) (cc := bytesSharedToVec_cc)
    (wrapAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom)
    (implAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom)
    (hints := bytesSharedToVec_hints) (fn := bytesSharedToVec_l2)
    (fun s0 xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧
            sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
            1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
          ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    hcode hven
    (shared_to_vec_impl_shared_atom_ok heap block lseAddr dqLse lseFlag
      sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
      hpl hctx hcas hshim halloc hmemcpy hldadd)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedToVecSharedSpec]; sep_perm)
    (fun rb => by
      dsimp only [sharedImplCowSpec]
      ipm enter as [pure hp, hrest]
      ipm goal split; · ipm goal pure; exact ⟨hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      ipm frame!)
    (fun _ _ => by dsimp only [sharedImplCowSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedToVecSharedSpec]; sep_perm)
    (hLower := fun envCtx maxCS cs hLe hCalls =>
      bytesSharedToVec_lowerSoundWith onExit pl ctx envCtx maxCS cs hcode hven hLe hCalls)

theorem shared_to_mut_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
      (sharedToMutUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x10 := by
        have h := List.all_eq_true.mp (show rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.relocs.all
          (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x10) = true by decide +kernel) r hr
        rcases hkind with hk | hk <;> simp [hk] at h ⊢ <;> exact h
      rw [hoff]; exact hpl.ven_shared_to_mut_tail)
  refine shared_sret_tail_wrap (ccTable := bytesSharedToMut_ccTable) (cc := bytesSharedToMut_cc)
    (wrapAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom)
    (implAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom)
    (hints := bytesSharedToMut_hints) (fn := bytesSharedToMut_l2)
    (fun s0 xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 len ∧ s0 = sretPtr ∧
            sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
            ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
            off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
            sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
          block sharedPtr 24 ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
      heap (physAvail + freePhysRefund 24) slotsAvail)
    hcode hven
    (shared_to_mut_impl_unique_atom_ok heap block sretPtr sharedPtr bufPtr ptr
      off len cap physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedToMutUniqueSpec]; sep_perm)
    (fun rb => by
      dsimp only [sharedToMutImplUniqueSpec]
      ipm enter as [pure hp, hrest]
      ipm goal split; · ipm goal pure; exact ⟨hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      ipm frame!)
    (fun _ _ => by dsimp only [sharedToMutImplUniqueSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedToMutUniqueSpec]; sep_perm)
    (hLower := fun envCtx maxCS cs hLe hCalls =>
      bytesSharedToMut_lowerSoundWith onExit pl ctx envCtx maxCS cs hcode hven hLe hCalls)

private def sharedToMutSharedDead : List Nat :=
  [1, 2, 3, 4, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25]

private def sharedToMutSharedHints' : Arm64AtomHints :=
  patchDeadHints sharedToMutSharedDead false bytesSharedToMutImpl_hints

private def sharedToMutSharedL1' : V4Fn :=
  patchDeadFn sharedToMutSharedDead false bytesSharedToMutImpl_l1

private def sharedToMutSharedL2' : V4Fn :=
  raiseL2 sharedToMutSharedL1'

private theorem sharedToMutShared_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
      bytesSharedToMutImpl_ccTable sharedToMutSharedHints' sharedToMutSharedL1' = true := by
  decide +kernel

private theorem sharedToMutShared_noTls' : fnUsesTlsBase sharedToMutSharedL1' = false := by
  decide +kernel

private theorem sharedToMutShared_liveVen {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
      sharedToMutSharedHints' pl :=
  liveVeneers_of_allowed _ _ pl [0x9c, 0xac, 0xc0, 0xd0] (by decide +kernel) (fun off hoff => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl
    · exact hpl.ven_shared_to_mut_shim
    · exact hpl.ven_shared_to_mut_alloc
    · exact hpl.ven_shared_to_mut_memcpy
    · exact hpl.ven_shared_to_mut_ldadd1)

private theorem shared_to_mut_impl_shared_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedImplCowSpec 32
        (fun s p n => let nBv := BitVec.ofNat 64 n; BytesMutValOwn s p nBv nBv (bytesMutInlineData 0#64 nBv))
        heap block lseAddr dqLse lseFlag sretPtr sharedPtr ptr refCnt dqSrc bs
        physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let entryAddr := pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id
  let callees : List (Arm64ExtCallee onExit ctx bytesSharedToMutImpl_ccTable .sysv) :=
    [mkShimCallee 1 2 (pl.symAddr rustNoAllocShimSym) hshim,
     mkAllocCallee 2 3 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc,
     mkMemcpyCallee 3 4 (pl.symAddr "memcpy") dqSrc bs hmemcpy,
     mkLdadd8Callee 4 3 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd]
  let extra := extraAddrOf pl sharedToMutSharedHints'
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 99 0 sharedToMutSharedL2'
        (FrameChunksAbLayout sharedToMutSharedHints'.frameSize sharedToMutSharedHints'.chunks))
      (Arm64ExtCallee.envCtxOf 99 entryAddr callees extra)
      (Arm64ExtCallee.stackOf 99 (80 + allocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := bytesSharedToMutImpl_cc) (extraSymAddr := extra) (by decide)
      (by dsimp only [callees, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by dsimp only [callees, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            List.map, Arm64ExtCallee.ofAbiCallOk]; decide) ?_
    intro envCtx hSym _ _ hEnvCalls
    refine lowerSound_liveVeneers_l2 (hints := sharedToMutSharedHints') (fn1 := sharedToMutSharedL1')
      allocStackNeed (fun d => Arm64ExtCallee.stackOf 99 (80 + allocStackNeed) callees d.sym)
      (by decide +kernel) (fun _ h => h) sharedToMutShared_noTls'
      hcode (sharedToMutShared_liveVen hpl) sharedToMutShared_ok'
      (by intro d hd
          simp only [sharedToMutSharedHints', patchDeadHints, bytesSharedToMutImpl_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [callees, mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
              Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf, rustNoAllocShimSpec, rdlAllocSpec,
              memcpyUninitSpec, aarch64Ldadd8Spec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd
        simp only [sharedToMutSharedHints', patchDeadHints, bytesSharedToMutImpl_hints,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩ <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, callees,
            mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee,
            Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, extra, extraAddrOf,
            sharedToMutSharedHints', patchDeadHints, bytesSharedToMutImpl_hints,
            rustNoAllocShimSym, rustAllocSym, ldadd8RelSym]))
      (by intro d hd
          simp only [sharedToMutSharedHints', patchDeadHints, bytesSharedToMutImpl_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [hSym] <;>
            simp [Arm64ExtCallee.symAddrOf, callees, mkShimCallee, mkAllocCallee,
              mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, extra, extraAddrOf,
              sharedToMutSharedHints', patchDeadHints, bytesSharedToMutImpl_hints])
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 0)
    (abiSpec := sharedImplCowSpec 32
      (fun s p n => let nBv := BitVec.ofNat 64 n; BytesMutValOwn s p nBv nBv (bytesMutInlineData 0#64 nBv))
      heap block lseAddr dqLse lseFlag sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed)
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [Arm64ExtCallee.stackOf, callees, mkShimCallee, mkAllocCallee,
          mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, sharedImplCowSpec])
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
          let n := bs.length
          ⌜a0 = sretPtr ∧ a1 = sharedPtr ∧ a2 = ptr ∧ a3 = BitVec.ofNat 64 n ∧
            sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
            1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
            mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
          ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      let n := bs.length
      let nBv := BitVec.ofNat 64 n
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
        ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
        BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
        heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedImplCowSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedImplCowSpec]; sep_perm)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2, a3] =>
          prog_inline; intro ab _; prog_enter; dsimp only
          ipm enter as [[_, [pure hp, hlse, hrc, hsrc, hsret, hheap]], halloca]
          rcases hp with ⟨rfl, rfl, rfl, rfl, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret32, hphys, hslots⟩
          have hal16 := shared_plus16_mod8 hshal hshbnd
          have hal16_7 := bv_and7_eq_zero_of_mod8 hal16
          have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
          have hn_b63 := bv_and_sign_eq_zero_of_lsb63_false (getLsbD_63_false_of_lt hn_lt63)
          have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hn_nz : BitVec.ofNat 64 bs.length ≠ 0#64 := by
            intro hz; have h := congrArg BitVec.toNat hz; rw [hn_toNat, BitVec.toNat_zero] at h; omega
          v5_ipm_do (repeat prog_pure)
          v5_ipm_do (refine wpOps_assert_prog rfl ?_ ?_; · simp [ProofLib.V4.envGet, hal16_7])
          v5_ipm_do prog_steps
          rw [ite_eq_left (by simp [hrc_ne])]
          v5_ipm_do prog_steps
          rw [ite_eq_right (by simp [hn_b63])]
          v5_ipm_do prog_steps
          rw [ite_eq_right (by simp [hn_nz])]
          v5_ipm_do prog_steps
          v5_ipm_do (prog_ext_call! => _)
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => newPtr)
          · rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by rw [show (1#64).toNat = 1 from rfl]; omega, hphys, hslots⟩
          ipm have pure hnew from hyp H
          rw [hn_toNat] at hnew
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => _dst)
          ipm have hdst from hyp H
          v5_ipm_do prog_steps_block
          v5_ipm_do (prog_ext_call! => rld)
          ipm have pure hrld from hyp H; subst hrld
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_branch_false
          ipm have [u0, u8, u16, u24] consuming hsret by ptsToUninit_split4 a0
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_reclaim
          dsimp only [matchGprList, BytesMutValOwn]
          rw [hn_toNat, add_neg_one_eq_sub_one rld, inline_data_zero_off_eq]
          ipm goal exists newPtr
          ipm goal split; · ipm goal pure; exact hnew
          ipm frame!)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    mkShimCallee, mkAllocCallee, mkMemcpyCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk] using hRes

theorem shared_to_mut_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
      (sharedToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans entails_emp (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x10 := by
        have h := List.all_eq_true.mp (show rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.relocs.all
          (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x10) = true by decide +kernel) r hr
        rcases hkind with hk | hk <;> simp [hk] at h ⊢ <;> exact h
      rw [hoff]; exact hpl.ven_shared_to_mut_tail)
  let n := bs.length
  let nBv := BitVec.ofNat 64 n
  refine shared_sret_tail_wrap (ccTable := bytesSharedToMut_ccTable) (cc := bytesSharedToMut_cc)
    (wrapAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom)
    (implAtom := rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom)
    (hints := bytesSharedToMut_hints) (fn := bytesSharedToMut_l2)
    (fun s0 xs => match xs with
      | [a0, a1, a2] =>
          ⌜a0 = sharedPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧
            sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
            1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
            mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
          ptsTo ptr dqSrc bs ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗
      BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    hcode hven
    (shared_to_mut_impl_shared_atom_ok heap block lseAddr dqLse lseFlag
      sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
      hpl hctx hshim halloc hmemcpy hldadd)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [sharedToMutSharedSpec]; sep_perm)
    (fun rb => by
      dsimp only [sharedImplCowSpec]
      ipm enter as [pure hp, hrest]
      ipm goal split; · ipm goal pure; exact ⟨hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      ipm frame!)
    (fun _ _ => by dsimp only [sharedImplCowSpec]; sep_perm)
    (fun _ _ => by dsimp only [sharedToMutSharedSpec]; sep_perm)
    (hLower := fun envCtx maxCS cs hLe hCalls =>
      bytesSharedToMut_lowerSoundWith onExit pl ctx envCtx maxCS cs hcode hven hLe hCalls)

end LibsignalBinary.Proofs.Wire.WireBytesVtableInternal
