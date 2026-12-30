/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.RuntimeV5RustNoAllocShimDecomp
import GeneratedLean.VDec.RuntimeV5RustAllocDecomp
import GeneratedLean.VDec.RuntimeV5RustDeallocDecomp
import GeneratedLean.VDec.RuntimeV5RustReallocDecomp
import GeneratedLean.VDec.RuntimeV5RustAllocZeroedDecomp
import GeneratedLean.VDec.RuntimeV5FinishGrowAllocDecomp
import GeneratedLean.VDec.RuntimeV5RawVecU8GrowOneDecomp
import GeneratedLean.VDec.RuntimeV5RawVecVecGrowOneDecomp
import GeneratedLean.VDec.RuntimeV5StringCloneDecomp

/-!
# Allocator Shims, `RawVec::grow_one`, and `String::clone` (`LibsignalBinary.Proofs.Runtime.AllocShims`)

ProofLib V5 (`MidProg` + `Arm64AbiLowerSoundTermNoTpidrWith`) proofs for the
`RuntimeAtoms` allocator shims, `RawVec::finish_grow` (`u8`), `RawVec::grow_one`
(`u8`, `Vec<u8>`, `String`), and `<String as Clone>::clone`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.AllocShims

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk CodeAtomLoaded ptsTo ptsToU64 ptsToUninit
  sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_relocs atomVeneersLoaded_of_noRelocs)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open ProofLib.V4 (V4Fn V4CallSpec Val CallConv CallConvId CallConvTable SymId AllocaId)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc arm64V4Arch aapcs64CallConv
  callConvToCallSig? checkArm64Atom fnUsesTlsBase isLiveAtomOffset atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundTermNoTpidrWith Arm64AbiLowerSoundTermNoTpidrWithMin FrameChunksAbLayout
  FrameChunksAbLayoutMin frameChunksNoLocalAllocas frameChunksAb
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_ctx abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr aapcs64GprVals)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBudgetSpec freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym rustReallocSym rustAllocZeroedSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec rdlAllocZeroedSpec callocNonOomSpec finishGrowFreshSpec
  finishGrowReallocSpec rdl_alloc_sym_ok rdl_dealloc_sym_ok rdl_dealloc_block_sym_ok rdl_realloc_sym_ok
  rdl_alloc_zeroed_sym_ok finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom
  rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
  rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
open LibsignalBinary.Proofs.Runtime.Defs (growOneU8Sym growOneVecU8Sym growOneStringSym stringCloneSym
  rawVecGrowOneU8Cap rawVecGrowOne24Cap finishGrowU8FreshSpec finishGrowU8ReallocSpec
  rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
  stringCloneEmptySpec stringCloneNonemptySpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open GeneratedLean.VDec.RuntimeV5RustNoAllocShimDecomp (rtRustNoAllocShim_ccTable rtRustNoAllocShim_hints
  rtRustNoAllocShim_l2 rtRustNoAllocShim_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5RustAllocDecomp (rtRustAlloc_ccTable rtRustAlloc_cc rtRustAlloc_hints
  rtRustAlloc_l2 rtRustAlloc_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5RustDeallocDecomp (rtRustDealloc_ccTable rtRustDealloc_cc rtRustDealloc_hints
  rtRustDealloc_l2 rtRustDealloc_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5RustReallocDecomp (rtRustRealloc_ccTable rtRustRealloc_cc rtRustRealloc_hints
  rtRustRealloc_l2 rtRustRealloc_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5RustAllocZeroedDecomp (rtRustAllocZeroed_ccTable rtRustAllocZeroed_cc
  rtRustAllocZeroed_hints rtRustAllocZeroed_l2 rtRustAllocZeroed_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5FinishGrowAllocDecomp (rtFinishGrowAlloc_ccTable rtFinishGrowAlloc_hints
  rtFinishGrowAlloc_l2 rtFinishGrowAlloc_lowerSoundWith)
open GeneratedLean.VDec.RuntimeV5RawVecU8GrowOneDecomp (rtRawVecU8GrowOne_ccTable rtRawVecU8GrowOne_cc
  rtRawVecU8GrowOne_hints rtRawVecU8GrowOne_l1 rtRawVecU8GrowOne_l2 rtRawVecU8GrowOne_atom_ok)
open GeneratedLean.VDec.RuntimeV5RawVecVecGrowOneDecomp (rtRawVecVecGrowOne_ccTable rtRawVecVecGrowOne_cc
  rtRawVecVecGrowOne_hints rtRawVecVecGrowOne_l1 rtRawVecVecGrowOne_l2 rtRawVecVecGrowOne_atom_ok)
open GeneratedLean.VDec.RuntimeV5StringCloneDecomp (rtStringClone_ccTable rtStringClone_cc rtStringClone_hints
  rtStringClone_l1 rtStringClone_l2 rtStringClone_atom_ok)

/-! ## 1. Shared ProofLib V5 Helpers -/

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ AtomSep.emp := by sep_cancel
private abbrev ctxAtom {pl : LinkPlacement} {ctx P : SepProp}
    (hctx : ctx ⊢ RuntimeLoadedCtx pl) (h : RuntimeLoadedCtx pl ⊢ P) : ctx ⊢ P := Entails.trans hctx h
private theorem ctx_pair {ctx P Q : SepProp} [SepPersistent ctx] (hP : ctx ⊢ P) (hQ : ctx ⊢ Q) : ctx ⊢ P ∗ Q :=
  Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono hP hQ)
private theorem veneer_single {atom : CodeAtom} {pl : LinkPlacement} {r0 : AtomSep.ObjLink.RelocSite}
    (hRel : atom.relocs = [r0]) (hVen : pl.veneerAt atom.id r0.offset = none) :
    AtomSep.emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  atomVeneersLoaded_of_relocs fun r hr _ => by rw [hRel] at hr; simp at hr; subst hr; exact hVen

/-- Shared `liveVeneers` + `minSp` L2 lowering helper for `v4_dead_offsets` atoms. -/
private theorem lowerSoundWith_minSp_liveVeneers_l2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn1 : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn1.cc = some cc) (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn1 = false) (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset hints r.offset → pl.veneerAt atom.id r.offset = none)
    (hChk : checkArm64Atom atom ccTable hints fn1 = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ desc calleeCc sig spec, desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig → envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)))
    (hNoData : hints.dataRefs = [] := by decide) (hNoInd : hints.indCallees = [] := by decide)
    (hNoGotP : hints.gotPairs = [] := by decide) (hNoTlsR : hints.tlsDescRefs = [] := by decide)
    (hNoIndC : hints.indCalls = [] := by decide) (hNoGotR : hints.gotRefs = [] := by decide)
    (hNoSyms : hints.syms = [] := by decide) (hNoTailA : hints.tailAllocCallees = [] := by decide)
    (hNoIndExt : hints.indCalleesExt = [] := by decide) (hNoTailInd : hints.tailAllocIndCallees = [] := by decide)
    (hNoJtExt : hints.jumpTablesExt = [] := by decide)
    (hTailTop : frameChunksNoLocalAllocas hints.chunks = true ∨ atom.relocs.all (fun r => r.kind != .jump26) = true := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks)
      (ProofLib.V4.L2.raiseFn .erased fn1 ProofLib.V4.L2.L2Hints.default) :=
  Arm64AbiLowerSoundTermNoTpidrWithMin.to_with (FrameChunksAbLayoutMin.nonempty _ _ _)
    (Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines (hPers := hPers) (ProofLib.V4.L2.raiseFn_meta .erased fn1 _).2.2
      (Entails.refl ctx) (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers fn1
        ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit atom pl ctx ccTable cc hints fn1 envCtx
        maxCalleeStack calleeStack hcc hPres hNoTls hCode
        (Entails.trans ctx_entails_emp (atomLiveVeneersLoaded_of_relocs hVen)) hChk hStackLe hCalls
        (hDataRefs := fun _ h => by simp [hNoData] at h) (hIndStackLe := fun _ h => by simp [hNoInd] at h)
        (hCallsInd := fun _ _ _ _ _ h => by simp [hNoInd] at h) (hGotPairs := fun _ h => by simp [hNoGotP] at h)
        (hTlsDescRefs := fun _ h => by simp [hNoTlsR] at h) (hTailTop := hTailTop.elim Or.inl (fun h => Or.inr (Or.inl h)))
        (hIndCalls := fun _ _ _ _ h => by simp [hNoIndC] at h) (hGotRefs := fun _ h => by simp [hNoGotR] at h)
        (hSyms := fun _ h => by simp [hNoSyms] at h) (hNoTailAlloc := fun _ h => by simp [hNoTailA] at h)
        (hNoIndExt := fun _ h => by simp [hNoIndExt] at h) (hNoTailInd := hNoTailInd)
        (hJumpTablesExt := fun _ h => by simp [hNoJtExt] at h)))

private abbrev paramExt {α : Type} (symAddr : SymId → BitVec 64) (ccTable : CallConvTable Arm64Loc)
    (s0 : SymId) (cId0 : CallConvId) (nArgs nRets : Nat)
    (preFn : α → List (BitVec 64) → SepProp) (postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp) : Arm64EnvCtx :=
  { Arm64EnvCtx.empty symAddr ccTable with
    calls := fun s cId sp => s = s0 ∧ cId = cId0 ∧ ∃ p, sp = mkV4GprSpec cId0 nArgs nRets (preFn p) (postFn p) }

private theorem extSound_param {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {symAddr : SymId → BitVec 64} {ccTable : CallConvTable Arm64Loc} {stackOf : SymId → Nat}
    {s0 : SymId} {cId0 : CallConvId} {nArgs nRets : Nat}
    {preFn : α → List (BitVec 64) → SepProp} {postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp}
    {abi : α → AtomSep.AbiSpec}
    (hCc : ccTable.lookup cId0 = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ p, (abi p).stackNeed ≤ stackOf s0)
    (hPre : ∀ p rb, preFn p (aapcs64GprVals nArgs rb) ⊢ (abi p).pre rb)
    (hPost : ∀ p rb rb', (abi p).post rb rb' ⊢ postFn p (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hCall : ∀ p, AbiCallOk onExit (symAddr s0) ctx (abi p) .sysv)
    (hSig0 : callConvToCallSig? (aapcs64CallConv nArgs nRets 0 0 false) (stackOf s0) .sysv =
      some (CallSig.c nArgs nRets (stackOf s0) .sysv) := by rfl)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (paramExt symAddr ccTable s0 cId0 nArgs nRets preFn postFn) stackOf .sysv := by
  intro s cId c sig sp hCall hLk hSig; rcases hCall with ⟨rfl, rfl, p, rfl⟩
  change ccTable.lookup cId = some c at hLk; rw [hCc] at hLk; obtain rfl := Option.some.inj hLk
  rw [hSig0] at hSig; obtain rfl := Option.some.inj hSig
  exact fnSpecAt_of_abiCallOk_gpr (hStack p) (hPre p) (hPost p) (hCall p) hA hR

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4, x5] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
  | xs => { (default : MachineRegs) with x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64, x3 := xs.getD 3 0#64 }

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega
private theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 9223372036854775808#64 = 0#64 := by bv_solve

private theorem ptsToUninit_split24 (p : BitVec 64) (hp : p.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit p 24 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := by
  have h1 := AtomSep.ptsToUninit_split p 8 16 (by omega)
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 8 8 (by
    have : (p + 8#64).toNat = p.toNat + 8 := by rw [BitVec.toNat_add]; change (p.toNat + 8) % 2 ^ 64 = _; omega
    omega)
  rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_solve] at h2
  exact Entails.trans (Entails.of_eq h1) (sepConj_mono_right _ (Entails.of_eq h2))

/-! ## 2. Allocator Shims (`__rust_no_alloc_shim_is_unstable_v2`, `__rust_{alloc,dealloc,realloc,alloc_zeroed}`) -/

theorem rust_no_alloc_shim_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec := by
  rw [hpl.sym_rust_no_alloc_shim]
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom.id) rtRustNoAllocShim_ccTable
  let P := MidProg.add MidProg.empty 0
    { fn := rtRustNoAllocShim_l2, cc := 0, abPred := FrameChunksAbLayout rtRustNoAllocShim_hints.frameSize rtRustNoAllocShim_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext (fun _ => 0) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty (arm64ExtSound_empty _ _ _)) rfl fun envCtx _ _ _ _ =>
      rtRustNoAllocShim_lowerSoundWith onExit pl ctx envCtx (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noRelocs (by decide)))
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 0) (nRets := 0)
    hLinked rfl (Nat.le_refl 0) (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hLen; cases xs with
  | cons _ _ => cases hLen
  | nil =>
    refine Entails.trans (sepConj_mono_left _ ctx_entails_emp) ?_; rw [emp_sepConj]
    prog_inline; intro _ _; dsimp only [List.map]; prog_enter; v5_vcgen

private abbrev tailShimFn (n : Nat) : V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks := [{ params := List.replicate n (.int .w64), ops := [], term := .tailCall 0 1 (List.range n).reverse }] }

private theorem tail_shim_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {nArgs nRets : Nat} {abiSpec : AtomSep.AbiSpec}
    {shimAtom : CodeAtom} {calleeSym : String} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    (hCallee : AbiCallOk onExit (pl.symAddr calleeSym) ctx abiSpec .sysv)
    (hLower : ∀ envCtx : Arm64EnvCtx,
      envCtx.symAddr = (fun s => if s == 0 then pl.symAddr calleeSym else pl.atomAddr shimAtom.id) → envCtx.callConvs = ccTable →
      (∀ s cId c sig sp, ccTable.lookup cId = some c → callConvToCallSig? c abiSpec.stackNeed .sysv = some sig → envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (if s == 0 then pl.symAddr calleeSym else pl.atomAddr shimAtom.id) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr shimAtom.id) ctx envCtx cc (hints.frameSize + abiSpec.stackNeed) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) fn)
    (hN : nArgs = 2 ∨ nArgs = 3 ∨ nArgs = 4 := by omega) (hFn : fn = tailShimFn nArgs := by rfl)
    (hCcEq : cc = aapcs64CallConv nArgs nRets 0 0 false := by rfl) (hFrame : hints.frameSize = 0 := by rfl)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv nArgs nRets 0 0 false) := by rfl)
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv nArgs nRets 0 0 false) := by rfl)
    (hPreEq : ∀ rb, abiSpec.pre (regsOfGprList (aapcs64GprVals nArgs rb)) = abiSpec.pre rb := by intro _; rfl)
    (hPostEq : ∀ rb rb', abiSpec.post (regsOfGprList (aapcs64GprVals nArgs rb)) (regsOfGprList (aapcs64GprVals nRets rb')) = abiSpec.post rb rb' := by intro _ _; rfl)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit (pl.atomAddr shimAtom.id) ctx abiSpec .sysv := by
  let symAddr : SymId → BitVec 64 := fun s => if s == 0 then pl.symAddr calleeSym else pl.atomAddr shimAtom.id
  let preFn := fun vs => abiSpec.pre (regsOfGprList vs)
  let postFn := fun vs rs => abiSpec.post (regsOfGprList vs) (regsOfGprList rs)
  let ext := (Arm64EnvCtx.empty symAddr ccTable).withCall 0 1 (mkV4GprSpec 1 nArgs nRets preFn postFn)
  let P := MidProg.add MidProg.empty 1 { fn := fn, cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks }
  have hExt : Arm64ExtSound onExit ctx ext (fun _ => abiSpec.stackNeed) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr ccTable _) hCc1 (Nat.le_refl _)
      (fun rb => Entails.of_eq (hPreEq rb)) (fun rb rb' => Entails.of_eq (hPostEq rb rb').symm) hCallee hA hR
  have hLinked : Arm64ProgLinked onExit ctx P ext (fun _ => abiSpec.stackNeed) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) hCc0 fun envCtx hSym _ hConv hEnv => by
      have hL := hLower envCtx hSym hConv hEnv; rw [hCcEq] at hL; rw [hFrame] at hL ⊢; rw [Nat.zero_add] at hL; exact hL
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := nArgs) (nRets := nRets)
    hLinked hCc0 (Nat.le_refl _) preFn postFn (fun rb => Entails.of_eq (hPreEq rb).symm) (fun rb rb' => Entails.of_eq (hPostEq rb rb'))
    (fun xs hLen => by
      refine Entails.trans (sepConj_mono_left _ ctx_entails_emp) ?_; rw [emp_sepConj]
      subst hFn; rcases hN with rfl | rfl | rfl <;>
      · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
        prog_inline; intro _ _; dsimp only [List.map]; prog_enter; prog_steps
        prog_ext_call (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..) with AtomSep.emp
        · exact Entails.of_eq (sepConj_emp _).symm
        · intro _; exact Entails.of_eq (sepConj_emp _)) hA hR

theorem rust_alloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_rust_alloc]
  exact tail_shim_in_runtime_ctx (nArgs := 2) (nRets := 1) (shimAtom := rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
    (ccTable := rtRustAlloc_ccTable) (cc := rtRustAlloc_cc) (hints := rtRustAlloc_hints) (fn := rtRustAlloc_l2)
    (AbiCallOk.mono_ctx (ctx_pair (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hm)
      (rdl_alloc_sym_ok m physAvail slotsAvail hpl.sym_rdl_alloc hpl.ven_rdl_alloc))
    (fun envCtx _ _ hEnv => rtRustAlloc_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed (fun _ => m.mallocStackNeed)
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) (Entails.trans ctx_entails_emp (veneer_single rfl hpl.ven_rust_alloc))
      (fun _ _ => Nat.le_refl _) (fun desc c sig sp hM hLk hSig hC => by
        simp only [rtRustAlloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hEnv 0 1 c sig sp hLk hSig hC⟩))

private theorem rust_dealloc_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AtomSep.AbiSpec}
    (hPreEq : ∀ rb, spec.pre (regsOfGprList (aapcs64GprVals 3 rb)) = spec.pre rb)
    (hPostEq : ∀ rb rb', spec.post (regsOfGprList (aapcs64GprVals 3 rb)) (regsOfGprList (aapcs64GprVals 0 rb')) = spec.post rb rb')
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hrdl : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rdlDeallocSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx spec := by
  rw [hpl.sym_rust_dealloc]
  exact tail_shim_in_runtime_ctx (nArgs := 3) (nRets := 0) (shimAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom)
    (ccTable := rtRustDealloc_ccTable) (cc := rtRustDealloc_cc) (hints := rtRustDealloc_hints) (fn := rtRustDealloc_l2)
    hrdl (fun envCtx _ _ hEnv => rtRustDealloc_lowerSoundWith onExit pl ctx envCtx spec.stackNeed (fun _ => spec.stackNeed)
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) (Entails.trans ctx_entails_emp (veneer_single rfl hpl.ven_rust_dealloc))
      (fun _ _ => Nat.le_refl _) (fun desc c sig sp hM hLk hSig hC => by
        simp only [rtRustDealloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hEnv 0 1 c sig sp hLk hSig hC⟩))
    (hPreEq := hPreEq) (hPostEq := hPostEq)

theorem rust_dealloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_core (fun _ => rfl) (fun _ _ => rfl) hpl hctx
    (AbiCallOk.mono_ctx (ctx_pair (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hm)
      (rdl_dealloc_sym_ok m refund physAvail slotsAvail hpl.sym_rdl_dealloc hpl.ven_rdl_dealloc))

theorem rust_dealloc_block_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_core (fun _ => rfl) (fun _ _ => rfl) hpl hctx
    (AbiCallOk.mono_ctx (ctx_pair (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hm)
      (rdl_dealloc_block_sym_ok m ptr req physAvail slotsAvail hpl.sym_rdl_dealloc hpl.ven_rdl_dealloc))

theorem rust_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_rust_realloc]
  exact tail_shim_in_runtime_ctx (nArgs := 4) (nRets := 1) (shimAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom)
    (ccTable := rtRustRealloc_ccTable) (cc := rtRustRealloc_cc) (hints := rtRustRealloc_hints) (fn := rtRustRealloc_l2)
    (AbiCallOk.mono_ctx (ctx_pair (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hm)
      (rdl_realloc_sym_ok m ptr bs oldReq physAvail slotsAvail hpl.sym_rdl_realloc hpl.ven_rdl_realloc))
    (fun envCtx _ _ hEnv => rtRustRealloc_lowerSoundWith onExit pl ctx envCtx (Nat.max 64 m.reallocStackNeed)
      (fun _ => Nat.max 64 m.reallocStackNeed) (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (Entails.trans ctx_entails_emp (veneer_single rfl hpl.ven_rust_realloc)) (fun _ _ => Nat.le_refl _)
      (fun desc c sig sp hM hLk hSig hC => by
        simp only [rtRustRealloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hEnv 0 1 c sig sp hLk hSig hC⟩))

theorem rust_alloc_zeroed_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) := by
  rw [hpl.sym_rust_alloc_zeroed]
  exact tail_shim_in_runtime_ctx (nArgs := 2) (nRets := 1) (shimAtom := rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom)
    (ccTable := rtRustAllocZeroed_ccTable) (cc := rtRustAllocZeroed_cc) (hints := rtRustAllocZeroed_hints) (fn := rtRustAllocZeroed_l2)
    (rdl_alloc_zeroed_sym_ok heap block maxReq physAvail slotsAvail callocStack hpl.sym_rdl_alloc_zeroed
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hpl.ven_rdl_alloc_zeroed hcalloc)
    (fun envCtx _ _ hEnv => rtRustAllocZeroed_lowerSoundWith onExit pl ctx envCtx (Nat.max 48 callocStack)
      (fun _ => Nat.max 48 callocStack) (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (Entails.trans ctx_entails_emp (veneer_single rfl hpl.ven_rust_alloc_zeroed)) (fun _ _ => Nat.le_refl _)
      (fun desc c sig sp hM hLk hSig hC => by
        simp only [rtRustAllocZeroed_hints, List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hEnv 0 1 c sig sp hLk hSig hC⟩))

/-! ## 3. `RawVecInner<u8>::finish_grow` (`alloc_cli`) -/

private abbrev fgU8SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym | 1 => pl.symAddr rustNoAllocShimSym | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id

private theorem finish_grow_u8_v4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (stackOf : SymId → Nat) (maxStack : Nat) (ext : Arm64EnvCtx)
    (abi : AtomSep.AbiSpec) (hpl : RuntimePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hSym : ext.symAddr = fgU8SymAddr pl) (hConv : ext.callConvs = rtFinishGrowAlloc_ccTable)
    (hS0 : stackOf 0 ≤ maxStack) (hS1 : stackOf 1 ≤ maxStack) (hS2 : stackOf 2 ≤ maxStack)
    (hS3 : stackOf 3 = 32 + maxStack) (hSn : 32 + maxStack ≤ abi.stackNeed)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hPre : ∀ rb, abi.pre rb ⊢ abi.pre (regsOfGprList (aapcs64GprVals 4 rb)))
    (hPost : ∀ rb rb', abi.post (regsOfGprList (aapcs64GprVals 4 rb)) (regsOfGprList (aapcs64GprVals 1 rb')) ⊢ abi.post rb rb')
    (hWp : ∀ x0 x1 x2 x3 : BitVec 64, abi.pre (regsOfGprList [x0, x1, x2, x3]) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 3
          { fn := rtFinishGrowAlloc_l2, cc := 0,
            abPred := FrameChunksAbLayout rtFinishGrowAlloc_hints.frameSize rtFinishGrowAlloc_hints.chunks })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3]
        (fun rets => matchGprList 1 rets fun rs => abi.post (regsOfGprList [x0, x1, x2, x3]) (regsOfGprList rs))) :
    AbiCallOk onExit (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx abi := by
  let P : MidProg := MidProg.add MidProg.empty 3
    { fn := rtFinishGrowAlloc_l2, cc := 0,
      abPred := FrameChunksAbLayout rtFinishGrowAlloc_hints.frameSize rtFinishGrowAlloc_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hConv]; rfl) fun envCtx _ _ _ hEnv => by
      have hL := rtFinishGrowAlloc_lowerSoundWith onExit pl ctx envCtx maxStack (fun d => stackOf d.sym) hcode
        (Entails.trans ctx_entails_emp (atomVeneersLoaded_of_relocs fun r hr _ => by
          simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact hpl.ven_finish_grow_b7_realloc
          · exact hpl.ven_finish_grow_b7_shim
          · exact hpl.ven_finish_grow_b7_alloc))
        (fun d hd => by simp only [rtFinishGrowAlloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> assumption)
        (fun desc c sig sp hM hLk hSig hC => by
          simp only [rtFinishGrowAlloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl | rfl
          · exact ⟨rfl, by simpa [hSym, fgU8SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 0 1 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩
          · exact ⟨rfl, by simpa [hSym, fgU8SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 1 2 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩
          · exact ⟨rfl, by simpa [hSym, fgU8SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 2 3 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩)
      rw [hS3, hSym]; exact hL
  have hCore := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1)
    hLinked (by rw [hConv]; rfl) (hS3 ▸ hSn) (fun vs => abi.pre (regsOfGprList vs))
    (fun vs rs => abi.post (regsOfGprList vs) (regsOfGprList rs)) hPre hPost fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
      exact Entails.trans (sepConj_mono_left _ ctx_entails_emp) (by rw [emp_sepConj]; exact hWp x0 x1 x2 x3)
  simpa [hSym, fgU8SymAddr] using hCore

theorem finish_grow_u8_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RuntimePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  let stackOf : SymId → Nat | 0 => 0 | 1 => 0 | 2 => allocStackNeed | _ => 32 + allocStackNeed
  let allocV4 := mkV4GprSpec 3 2 1
    (fun vs => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).pre (regsOfGprList vs))
    (fun vs rs => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).post (regsOfGprList vs) (regsOfGprList rs))
  let ext := ((Arm64EnvCtx.empty (fgU8SymAddr pl) rtFinishGrowAlloc_ccTable).withCall 1 2
    (mkV4GprSpec 2 0 0 (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp))).withCall 2 3 allocV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ stackOf)
        rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hshim)
      rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) halloc
  refine finish_grow_u8_v4_ok stackOf allocStackNeed ext _ hpl hcode rfl rfl
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) rfl (Nat.le_refl _) hExt (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro x0 x1 x2 x3; dsimp only [finishGrowU8FreshSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, houtBd, hx1, h1, hMax, hPhys, hSlots⟩ => ?_
  subst hx0; subst hx1
  have hBit63 := getLsbD_63_false_of_toNat_lt (Nat.lt_of_le_of_lt hMax max_malloc_req_lt_pow63)
  have hx3Ne : x3 ≠ 0#64 := fun h => by rw [h] at h1; simp at h1
  prog_inline; intro _ _; prog_enter; v5_vcgen [hBit63, hx3Ne]; prog_ext_call! => _; v5_vcgen
  prog_ext_call! => newPtr
  · dsimp only [regsOfGprList]; exact ⟨h1, hMax, by decide, by simpa using h1, hPhys, hSlots⟩
  dsimp only [regsOfGprList]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
    newPtr.toNat + x3.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + x3.toNat ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
  sep_apply (ptsToUninit_split24 x0 houtBd); v5_vcgen [hNewNe]
  dsimp only [matchGprList]; refine Entails.trans ?_ (sepExists_intro _ newPtr)
  rw [show BitVec.ofNat 64 x3.toNat = x3 by simp]
  refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
  change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
    ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗
    ptsTo (x0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 x3)) ∗ _
  sep_perm

theorem finish_grow_u8_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) (hpl : RuntimePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  let stackOf : SymId → Nat | 0 => reallocStackNeed | 1 => 0 | 2 => 0 | _ => 32 + reallocStackNeed
  let preF (oldReq : Nat) (vs : List (BitVec 64)) :=
    (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed).pre (regsOfGprList vs)
  let postF (oldReq : Nat) (vs rs : List (BitVec 64)) :=
    (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed).post (regsOfGprList vs) (regsOfGprList rs)
  let ext := paramExt (fgU8SymAddr pl) rtFinishGrowAlloc_ccTable 0 1 4 1 preF postF
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    extSound_param (s0 := 0) (cId0 := 1) (nArgs := 4) (nRets := 1)
      rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) hrealloc
  refine finish_grow_u8_v4_ok stackOf reallocStackNeed ext _ hpl hcode rfl rfl
    (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) rfl (Nat.le_refl _) hExt (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro x0 x1 x2 x3; dsimp only [finishGrowU8ReallocSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, houtBd, hx1Ne, hx2, holdNe, hBsLe, hOldLe, h1, hMax, hPhys, hSlots⟩ => ?_
  subst hx0; subst hx2
  have hBit63 := getLsbD_63_false_of_toNat_lt (Nat.lt_of_le_of_lt hMax max_malloc_req_lt_pow63)
  prog_inline; intro _ _; prog_enter; v5_vcgen [hBit63, hx1Ne]
  rw [show x1.toNat.sub bs.length = x1.toNat - bs.length from rfl]
  prog_ext_call! (⟨rfl, rfl, x1.toNat, rfl⟩ : ext.calls 0 1 (mkV4GprSpec 1 4 1 (preF x1.toNat) (postF x1.toNat))) => newPtr
  · dsimp only [regsOfGprList]; exact ⟨rfl, holdNe, by decide, by simpa using h1, hBsLe, hOldLe, h1, hMax, hPhys, hSlots⟩
  dsimp only [regsOfGprList]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
    newPtr.toNat + x3.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + x3.toNat ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
  sep_apply (ptsToUninit_split24 x0 houtBd); v5_vcgen [hNewNe]
  dsimp only [matchGprList]; refine Entails.trans ?_ (sepExists_intro _ newPtr)
  rw [show BitVec.ofNat 64 x3.toNat = x3 by simp]
  refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
  change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
    ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗
    ptsTo (x0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 x3)) ∗ _
  sep_perm

theorem finish_grow_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  finish_grow_u8_fresh_atom_ok m outPtr physAvail slotsAvail m.mallocStackNeed hpl
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (rust_no_alloc_shim_in_runtime_ctx hpl hctx) (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm)

theorem finish_grow_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl)
    (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  finish_grow_u8_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed) hpl
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl hctx hm)

/-! ## 4. `RawVec<u8>::grow_one` (`alloc_cli`) -/

private theorem grow_one_ab8_props {minSp : Nat} {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayoutMin minSp 64 [.localAlloca 0 32, .saved, .saved, .saved, .saved] ab)
    (h64 : 64 ≤ minSp) (hMax : minSp ≤ 0xfffffffffffffff0) :
    (ab 0 + 8#64) ≠ 0#64 ∧ (ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  obtain ⟨sp0, hAl, hMin, rfl⟩ := hab
  have hSp : 64 ≤ sp0.toNat := Nat.le_trans h64 (hMin hMax)
  have hEq : frameChunksAb sp0 64 [.localAlloca 0 32, .saved, .saved, .saved, .saved] 0 = sp0 - 64#64 := by
    change sp0 + BitVec.ofInt 64 (-64) = sp0 - 64#64; bv_solve
  rw [hEq, show (sp0 - 64#64) + 8#64 = sp0 - 56#64 by bv_solve]
  have hToNat : (sp0 - 56#64).toNat = sp0.toNat - 56 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 56 + sp0.toNat) % 2 ^ 64 = sp0.toNat - 56; omega
  refine ⟨fun h0 => by have := congrArg BitVec.toNat h0; simp at this; omega, by omega, by omega⟩

private theorem grow_one_select_cap {oldCap minCap : Nat}
    (hMax : Nat.max (2 * oldCap) minCap < 2 ^ 63) :
    (if (BitVec.ofNat 64 minCap).ult (BitVec.ofNat 64 oldCap <<< 1) = true then
      BitVec.ofNat 64 oldCap <<< 1
    else BitVec.ofNat 64 minCap) = BitVec.ofNat 64 (Nat.max (2 * oldCap) minCap) := by
  have hOld : oldCap < 2 ^ 62 := by simp only [Nat.max_def] at hMax; split at hMax <;> omega
  have hMin : minCap < 2 ^ 63 := by simp only [Nat.max_def] at hMax; split at hMax <;> omega
  have hDbl : (BitVec.ofNat 64 oldCap <<< 1) = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  rw [hDbl, BitVec.ult, show (BitVec.ofNat 64 (2 * oldCap)).toNat = 2 * oldCap by simp; omega,
    show (BitVec.ofNat 64 minCap).toNat = minCap by simp; omega]
  by_cases h : minCap < 2 * oldCap
  · simp [h, Nat.max_def, show ¬(2 * oldCap ≤ minCap) by omega]
  · simp [h, show 2 * oldCap ≤ minCap by omega]

private abbrev growOneU8SymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
  else pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom.id

private abbrev growOne24SymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then
    pl.atomAddr VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
  else pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id

private theorem grow_one_u8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {fgStack : Nat}
    {fgAbi : BitVec 64 → AtomSep.AbiSpec} {callerAbi : AtomSep.AbiSpec}
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hFg : ∀ p, AbiCallOk onExit (growOneU8SymAddr pl 0) ctx (fgAbi p) .sysv)
    (hCallerStack : 64 + fgStack ≤ callerAbi.stackNeed)
    (hWp : ∀ x0 : BitVec 64, callerAbi.pre (regsOfGprList [x0]) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1
          { fn := rtRawVecU8GrowOne_l2, cc := 0,
            abPred := FrameChunksAbLayoutMin (64 + fgStack) rtRawVecU8GrowOne_hints.frameSize rtRawVecU8GrowOne_hints.chunks })
        (paramExt (growOneU8SymAddr pl) rtRawVecU8GrowOne_ccTable 0 1 4 1
          (fun p vs => (fgAbi p).pre (regsOfGprList vs)) (fun p vs rs => (fgAbi p).post (regsOfGprList vs) (regsOfGprList rs)))
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [.int .w64 x0]
        (fun rets => matchGprList 1 rets fun rs => callerAbi.post (regsOfGprList [x0]) (regsOfGprList rs)))
    (hFgStack : ∀ p, (fgAbi p).stackNeed ≤ fgStack := by intro _; exact Nat.le_refl _)
    (hFgPre : ∀ p rb, (fgAbi p).pre (regsOfGprList (aapcs64GprVals 4 rb)) ⊢ (fgAbi p).pre rb := by intro _ _; exact Entails.refl _)
    (hFgPost : ∀ p rb rb', (fgAbi p).post rb rb' ⊢ (fgAbi p).post (regsOfGprList (aapcs64GprVals 4 rb)) (regsOfGprList (aapcs64GprVals 1 rb')) := by intro _ _ _; exact Entails.refl _)
    (hCPre : ∀ rb, callerAbi.pre rb ⊢ callerAbi.pre (regsOfGprList (aapcs64GprVals 1 rb)) := by intro _; exact Entails.refl _)
    (hCPost : ∀ rb rb', callerAbi.post (regsOfGprList (aapcs64GprVals 1 rb)) (regsOfGprList (aapcs64GprVals 1 rb')) ⊢ callerAbi.post rb rb' := by intro _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx callerAbi := by
  rw [hpl.sym_grow_one_u8]
  let ext := paramExt (growOneU8SymAddr pl) rtRawVecU8GrowOne_ccTable 0 1 4 1
    (fun p vs => (fgAbi p).pre (regsOfGprList vs)) (fun p vs rs => (fgAbi p).post (regsOfGprList vs) (regsOfGprList rs))
  let stackOf : SymId → Nat | 0 => fgStack | _ => 64 + fgStack
  let P : MidProg := MidProg.add MidProg.empty 1
    { fn := rtRawVecU8GrowOne_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (64 + fgStack) rtRawVecU8GrowOne_hints.frameSize rtRawVecU8GrowOne_hints.chunks }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    extSound_param (s0 := 0) (cId0 := 1) (nArgs := 4) (nRets := 1) rfl hFgStack hFgPre hFgPost hFg
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv =>
      lowerSoundWith_minSp_liveVeneers_l2 rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
        rtRawVecU8GrowOne_ccTable rtRawVecU8GrowOne_cc rtRawVecU8GrowOne_hints rtRawVecU8GrowOne_l1
        envCtx fgStack (fun _ => fgStack) rfl (fun _ h => h) rfl
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (fun r hr _ hLive => by
          simp only [rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hpl.ven_grow_one_u8_fg
          · exfalso; simp [isLiveAtomOffset, rtRawVecU8GrowOne_hints] at hLive)
        rtRawVecU8GrowOne_atom_ok (fun _ _ => Nat.le_refl _)
        (fun d c sig sp hd hLk hSig hC => by
          simp only [rtRawVecU8GrowOne_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          exact ⟨rfl, by simpa [ext, paramExt, Arm64EnvCtx.empty, growOneU8SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom] using hEnv 0 1 c sig sp hLk hSig hC⟩)
  exact abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1)
    hLinked rfl hCallerStack (fun vs => callerAbi.pre (regsOfGprList vs)) (fun vs rs => callerAbi.post (regsOfGprList vs) (regsOfGprList rs))
    hCPre hCPost fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
      exact Entails.trans (sepConj_mono_left _ ctx_entails_emp) (by rw [emp_sepConj]; exact hWp x0)

theorem grow_one_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) := by
  refine grow_one_u8_ok (fgStack := 32 + m.mallocStackNeed)
    (fgAbi := fun outPtr => finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed)
    hpl hctx (fun outPtr => finish_grow_u8_fresh_in_runtime_ctx m outPtr physAvail slotsAvail hpl hctx hm)
    (by simp only [rawVecGrowOneU8FreshSpec]; omega) ?_
  intro x0; dsimp only [rawVecGrowOneU8FreshSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, _, hPhys, hSlots⟩ => ?_; subst hx0
  have hMinMax : 64 + (32 + m.mallocStackNeed) ≤ 0xfffffffffffffff0 := by have := m.mallocStackNeed_le; omega
  prog_inline; intro ab hAb
  have ⟨hOutNe, hOutAl, hOutBd⟩ := grow_one_ab8_props hAb (by omega) hMinMax
  prog_alloca_split (ab 0) into [8, 24]; prog_enter; v5_vcgen
  rw [show (if (8#64 : BitVec 64).ult (0#64 <<< 1) = true then (0#64 : BitVec 64) <<< 1 else 8#64) = 8#64 by decide]
  prog_ext_call! (⟨rfl, rfl, ab 0 + 8#64, rfl⟩ : (paramExt (growOneU8SymAddr pl) rtRawVecU8GrowOne_ccTable 0 1 4 1 _ _).calls 0 1 _) => _r
  · dsimp only [regsOfGprList]; exact ⟨rfl, hOutNe, hOutAl, hOutBd, rfl, by decide, by dsimp [MAX_MALLOC_REQ]; omega, hPhys, hSlots⟩
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun newPtr => ?_)
  dsimp only [regsOfGprList]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 8 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
  v5_vcgen; prog_reclaim; simp only [matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
  change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 8#64)) ∗ ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗ _
  sep_perm

theorem grow_one_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  let rs := Nat.max 64 m.reallocStackNeed
  refine grow_one_u8_ok (fgStack := 32 + rs)
    (fgAbi := fun outPtr => finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail rs)
    hpl hctx (fun outPtr => finish_grow_u8_realloc_in_runtime_ctx m outPtr oldPtr bs physAvail slotsAvail hpl hctx hm)
    (by simp only [rawVecGrowOneU8ReallocSpec]; omega) ?_
  intro x0; dsimp only [rawVecGrowOneU8ReallocSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, _, hOldPos, hOldPtrNe, hBsLe, hMaxCap, hPhys, hSlots⟩ => ?_; subst hx0
  have hNewCapLt : rawVecGrowOneU8Cap oldCap < 2 ^ 63 := Nat.lt_of_le_of_lt hMaxCap max_malloc_req_lt_pow63
  have hOldCapLt : oldCap < 2 ^ 64 := by simp only [rawVecGrowOneU8Cap, Nat.max_def] at hNewCapLt; split at hNewCapLt <;> omega
  have hOldToNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by simp; omega
  have hOldNe : BitVec.ofNat 64 oldCap ≠ 0#64 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  have hNewToNat : (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)).toNat = rawVecGrowOneU8Cap oldCap := by simp; omega
  have hCapSel : (if (8#64 : BitVec 64).ult (BitVec.ofNat 64 oldCap <<< 1) = true then BitVec.ofNat 64 oldCap <<< 1 else 8#64) =
      BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap) := grow_one_select_cap (oldCap := oldCap) (minCap := 8) hNewCapLt
  have hMinMax : 64 + (32 + rs) ≤ 0xfffffffffffffff0 := by have := m.reallocStackNeed_le; simp only [rs, Nat.max_def]; split <;> omega
  prog_inline; intro ab hAb
  have ⟨hOutNe, hOutAl, hOutBd⟩ := grow_one_ab8_props hAb (by omega) hMinMax
  prog_alloca_split (ab 0) into [8, 24]; prog_enter; v5_vcgen
  rw [hCapSel]
  prog_ext_call (⟨rfl, rfl, ab 0 + 8#64, rfl⟩ : (paramExt (growOneU8SymAddr pl) rtRawVecU8GrowOne_ccTable 0 1 4 1 _ _).calls 0 1 _)
    with (ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)
  · dsimp only [mkV4GprSpec, matchGprList, finishGrowU8ReallocSpec, regsOfGprList]
    rw [hOldToNat, hNewToNat, show oldCap.sub bs.length = oldCap - bs.length from rfl]
    refine Entails.trans (by change _ ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) ∗ AtomSep.emp) ⊢ _; sep_cancel)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hOutNe, hOutAl, hOutBd, hOldNe, rfl, hOldPtrNe, hBsLe,
        by simp only [rawVecGrowOneU8Cap, Nat.max_def]; split <;> omega,
        by simp only [rawVecGrowOneU8Cap, Nat.max_def]; split <;> omega, hMaxCap, hPhys, hSlots⟩ (Entails.refl _)))
  · intro rets; rcases rets with _ | ⟨r, rs'⟩
    · change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
    · rcases r with ⟨w, _r⟩ | _ | _ <;> try (change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim)
      cases w <;> try (change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim)
      rcases rs' with _ | _
      · dsimp only [mkV4GprSpec, matchGprList, finishGrowU8ReallocSpec, regsOfGprList]; rw [hOldToNat, hNewToNat]
        refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun newPtr => ?_)
        refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + rawVecGrowOneU8Cap oldCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + rawVecGrowOneU8Cap oldCap ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
        rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
        v5_vcgen; prog_reclaim; simp only [matchGprList]
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
        change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rawVecGrowOneU8Cap oldCap)))) ∗
          ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗ _
        sep_perm
      · change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim

/-! ## 5. `RawVec<Vec<u8>>::grow_one` / `RawVec<String>::grow_one` (`std`, 24-byte elements) -/

private theorem grow_one_24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {fgStack : Nat}
    {fgAbi : BitVec 64 → AtomSep.AbiSpec} {callerAbi : AtomSep.AbiSpec}
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hFg : ∀ p, AbiCallOk onExit (growOne24SymAddr pl 0) ctx (fgAbi p) .sysv)
    (hFgPost : ∀ p rb rb', (fgAbi p).post rb rb' ⊢ ∃ₛ newPtr : BitVec 64,
      (fgAbi p).post (regsOfGprList (aapcs64GprVals 6 rb)) { (default : MachineRegs) with x0 := newPtr })
    (hCallerStack : 64 + fgStack ≤ callerAbi.stackNeed)
    (hWp : ∀ x0 : BitVec 64, callerAbi.pre (regsOfGprList [x0]) ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1
          { fn := rtRawVecVecGrowOne_l2, cc := 0,
            abPred := FrameChunksAbLayoutMin (64 + fgStack) rtRawVecVecGrowOne_hints.frameSize rtRawVecVecGrowOne_hints.chunks })
        (paramExt (growOne24SymAddr pl) rtRawVecVecGrowOne_ccTable 0 1 6 0
          (fun p vs => (fgAbi p).pre (regsOfGprList vs))
          (fun p vs _ => ∃ₛ newPtr : BitVec 64, (fgAbi p).post (regsOfGprList vs) { (default : MachineRegs) with x0 := newPtr }))
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [.int .w64 x0]
        (fun rets => matchGprList 0 rets fun rs => callerAbi.post (regsOfGprList [x0]) (regsOfGprList rs)))
    (hFgStack : ∀ p, (fgAbi p).stackNeed ≤ fgStack := by intro _; exact Nat.le_refl _)
    (hFgPre : ∀ p rb, (fgAbi p).pre (regsOfGprList (aapcs64GprVals 6 rb)) ⊢ (fgAbi p).pre rb := by intro _ _; exact Entails.refl _)
    (hCPre : ∀ rb, callerAbi.pre rb ⊢ callerAbi.pre (regsOfGprList (aapcs64GprVals 1 rb)) := by intro _; exact Entails.refl _)
    (hCPost : ∀ rb rb', callerAbi.post (regsOfGprList (aapcs64GprVals 1 rb)) (regsOfGprList (aapcs64GprVals 0 rb')) ⊢ callerAbi.post rb rb' := by intro _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id) ctx callerAbi := by
  let ext := paramExt (growOne24SymAddr pl) rtRawVecVecGrowOne_ccTable 0 1 6 0
    (fun p vs => (fgAbi p).pre (regsOfGprList vs))
    (fun p vs _ => ∃ₛ newPtr : BitVec 64, (fgAbi p).post (regsOfGprList vs) { (default : MachineRegs) with x0 := newPtr })
  let stackOf : SymId → Nat | 0 => fgStack | _ => 64 + fgStack
  let P : MidProg := MidProg.add MidProg.empty 1
    { fn := rtRawVecVecGrowOne_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (64 + fgStack) rtRawVecVecGrowOne_hints.frameSize rtRawVecVecGrowOne_hints.chunks }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    extSound_param (s0 := 0) (cId0 := 1) (nArgs := 6) (nRets := 0) rfl hFgStack hFgPre hFgPost hFg
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv =>
      lowerSoundWith_minSp_liveVeneers_l2 rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
        rtRawVecVecGrowOne_ccTable rtRawVecVecGrowOne_cc rtRawVecVecGrowOne_hints rtRawVecVecGrowOne_l1
        envCtx fgStack (fun _ => fgStack) rfl (fun _ h => h) rfl
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (fun r hr _ hLive => by
          simp only [rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hpl.ven_grow_one_std_fg
          · exfalso; simp [isLiveAtomOffset, rtRawVecVecGrowOne_hints] at hLive)
        rtRawVecVecGrowOne_atom_ok (fun _ _ => Nat.le_refl _)
        (fun d c sig sp hd hLk hSig hC => by
          simp only [rtRawVecVecGrowOne_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          have hAl := hpl.alias_finish_grow_std
          dsimp only [LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom] at hAl
          exact ⟨rfl, by simpa [ext, paramExt, Arm64EnvCtx.empty, growOne24SymAddr, hAl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hEnv 0 1 c sig sp hLk hSig hC⟩)
  exact abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl hCallerStack (fun vs => callerAbi.pre (regsOfGprList vs)) (fun vs rs => callerAbi.post (regsOfGprList vs) (regsOfGprList rs))
    hCPre hCPost fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
      exact Entails.trans (sepConj_mono_left _ ctx_entails_emp) (by rw [emp_sepConj]; exact hWp x0)

theorem grow_one_24_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) := by
  refine grow_one_24_ok (fgStack := 48 + m.mallocStackNeed)
    (fgAbi := fun outPtr => finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed)
    hpl hctx
    (fun outPtr => finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail m.mallocStackNeed
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hpl.ven_finish_grow_std_shim hpl.ven_finish_grow_std_alloc
      (rust_no_alloc_shim_in_runtime_ctx hpl hctx) (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm))
    (fun _ rb rb' => by refine Entails.trans ?_ (sepExists_intro _ rb'.x0); dsimp only [finishGrowFreshSpec, regsOfGprList, aapcs64GprVals]; exact Entails.refl _)
    (by simp only [rawVecGrowOne24FreshSpec]; omega) ?_
  intro x0; dsimp only [rawVecGrowOne24FreshSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, _, hPhys, hSlots⟩ => ?_; subst hx0
  have hMinMax : 64 + (48 + m.mallocStackNeed) ≤ 0xfffffffffffffff0 := by have := m.mallocStackNeed_le; omega
  prog_inline; intro ab hAb
  have ⟨_, _, hOutBd⟩ := grow_one_ab8_props hAb (by omega) hMinMax
  prog_alloca_split (ab 0) into [8, 24]; prog_enter; v5_vcgen
  rw [show (if (4#64 : BitVec 64).ult (0#64 <<< 1) = true then (0#64 : BitVec 64) <<< 1 else 4#64) = 4#64 by decide]
  prog_ext_call! (⟨rfl, rfl, ab 0 + 8#64, rfl⟩ : (paramExt (growOne24SymAddr pl) rtRawVecVecGrowOne_ccTable 0 1 6 0 _ _).calls 0 1 _) => _
  · dsimp only [regsOfGprList]; exact ⟨rfl, hOutBd, rfl, by decide, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by decide, hPhys, hSlots⟩
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun newPtr => ?_)
  dsimp only [finishGrowFreshSpec, regsOfGprList]; rw [show (24#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat = 96 by decide]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 96 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
  v5_vcgen; prog_reclaim; simp only [matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
  change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 4#64)) ∗ ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗ _
  sep_perm

theorem grow_one_24_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  let rs := Nat.max 64 m.reallocStackNeed
  refine grow_one_24_ok (fgStack := 48 + rs)
    (fgAbi := fun outPtr => finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail rs)
    hpl hctx
    (fun outPtr => finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail rs
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) hpl.ven_finish_grow_std_realloc
      (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl hctx hm))
    (fun _ rb rb' => by refine Entails.trans ?_ (sepExists_intro _ rb'.x0); dsimp only [finishGrowReallocSpec, regsOfGprList, aapcs64GprVals]; exact Entails.refl _)
    (by simp only [rawVecGrowOne24ReallocSpec]; omega) ?_
  intro x0; dsimp only [rawVecGrowOne24ReallocSpec, regsOfGprList]
  refine pure_sepConj_elim_left fun ⟨hx0, _, _, _, hOldPos, hOldPtrNe, hBsLe, hMaxReq, hPhys, hSlots⟩ => ?_; subst hx0
  have hNewReqLt : 24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 := Nat.lt_of_le_of_lt hMaxReq max_malloc_req_lt_pow63
  have hNewCapLt : rawVecGrowOne24Cap oldCap < 2 ^ 63 := by omega
  have hOldCapLt : oldCap < 2 ^ 64 := by simp only [rawVecGrowOne24Cap, Nat.max_def] at hNewCapLt; split at hNewCapLt <;> omega
  have hOldToNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by simp; omega
  have hOldNe : BitVec.ofNat 64 oldCap ≠ 0#64 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  have hNewToNat : (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)).toNat = rawVecGrowOne24Cap oldCap := by simp; omega
  have hCapSel : (if (4#64 : BitVec 64).ult (BitVec.ofNat 64 oldCap <<< 1) = true then BitVec.ofNat 64 oldCap <<< 1 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap) := grow_one_select_cap (oldCap := oldCap) (minCap := 4) hNewCapLt
  have hMinMax : 64 + (48 + rs) ≤ 0xfffffffffffffff0 := by have := m.reallocStackNeed_le; simp only [rs, Nat.max_def]; split <;> omega
  prog_inline; intro ab hAb
  have ⟨_, _, hOutBd⟩ := grow_one_ab8_props hAb (by omega) hMinMax
  prog_alloca_split (ab 0) into [8, 24]; prog_enter; v5_vcgen
  rw [hCapSel]; have h24 : (24#64 : BitVec 64).toNat = 24 := by decide
  prog_ext_call (⟨rfl, rfl, ab 0 + 8#64, rfl⟩ : (paramExt (growOne24SymAddr pl) rtRawVecVecGrowOne_ccTable 0 1 6 0 _ _).calls 0 1 _)
    with (ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)
  · dsimp only [mkV4GprSpec, matchGprList, finishGrowReallocSpec, regsOfGprList]
    rw [h24, hOldToNat, hNewToNat, show (24 * oldCap).sub bs.length = 24 * oldCap - bs.length from rfl]
    refine Entails.trans (by change _ ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) ∗ AtomSep.emp) ⊢ _; sep_cancel)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hOutBd, hOldNe, rfl, hOldPtrNe, hBsLe,
        by simp only [rawVecGrowOne24Cap, Nat.max_def]; split <;> omega,
        by simp only [rawVecGrowOne24Cap, Nat.max_def]; split <;> omega, hMaxReq, by decide,
        by have : (8#64 : BitVec 64).toNat = 8 := by decide
           simp only [rawVecGrowOne24Cap, Nat.max_def]; split <;> omega,
        hPhys, hSlots⟩ (Entails.refl _)))
  · intro rets; rcases rets with _ | _
    · dsimp only [mkV4GprSpec, matchGprList, finishGrowReallocSpec, regsOfGprList]; rw [h24, hOldToNat, hNewToNat]
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun newPtr => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 24 * rawVecGrowOne24Cap oldCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + 24 * rawVecGrowOne24Cap oldCap ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
      rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_solve, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_solve]
      v5_vcgen; prog_reclaim; simp only [matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
      change _ ⊢ ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rawVecGrowOne24Cap oldCap)))) ∗
        ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗ _
      sep_perm
    · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim

theorem grow_one_vec_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_vec_u8]; exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_vec_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_vec_u8]; exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

theorem grow_one_string_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_string]; exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_string_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_string]; exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

/-! ## 6. `<String as Clone>::clone` -/

private abbrev stringCloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr "memcpy"
  | _ => pl.atomAddr rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id

private theorem string_clone_v4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (stackOf : SymId → Nat) (maxStack : Nat) (ext : Arm64EnvCtx)
    (abi : AtomSep.AbiSpec) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hSym : ext.symAddr = stringCloneSymAddr pl) (hConv : ext.callConvs = rtStringClone_ccTable)
    (hS0 : stackOf 0 ≤ maxStack) (hS1 : stackOf 1 ≤ maxStack) (hS2 : stackOf 2 ≤ maxStack)
    (hS3 : stackOf 3 = 48 + maxStack) (hStack : stackOf 3 = abi.stackNeed)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hPre : ∀ rb, abi.pre rb ⊢ abi.pre { (default : MachineRegs) with x8 := rb.x8, x0 := rb.x0 })
    (hPost : ∀ rb rb', abi.post default default ⊢ abi.post rb rb')
    (hWp : ∀ sret src : BitVec 64, abi.pre { (default : MachineRegs) with x8 := sret, x0 := src } ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 3
          { fn := rtStringClone_l2, cc := 0,
            abPred := FrameChunksAbLayoutMin (48 + maxStack) rtStringClone_hints.frameSize rtStringClone_hints.chunks })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 sret, .int .w64 src]
        (fun rets => match rets with | [] => abi.post default default | _ => ⌜False⌝)) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx abi := by
  rw [hpl.sym_string_clone]
  let P : MidProg := MidProg.add MidProg.empty 3
    { fn := rtStringClone_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (48 + maxStack) rtStringClone_hints.frameSize rtStringClone_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hConv]; rfl) fun envCtx _ _ _ hEnv => by
      have hL := lowerSoundWith_minSp_liveVeneers_l2
        rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
        rtStringClone_ccTable rtStringClone_cc rtStringClone_hints rtStringClone_l1
        envCtx maxStack (fun d => stackOf d.sym) rfl (fun _ h => h) rfl
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (fun r hr _ hLive => by
          simp only [rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hpl.ven_string_clone_shim
          · exact hpl.ven_string_clone_alloc
          · exact hpl.ven_string_clone_memcpy
          · exfalso; simp [isLiveAtomOffset, rtStringClone_hints] at hLive)
        rtStringClone_atom_ok
        (fun d hd => by simp only [rtStringClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> assumption)
        (fun desc c sig sp hM hLk hSig hC => by
          simp only [rtStringClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with rfl | rfl | rfl
          · exact ⟨rfl, by simpa [hSym, stringCloneSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 0 1 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩
          · exact ⟨rfl, by simpa [hSym, stringCloneSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 1 2 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩
          · exact ⟨rfl, by simpa [hSym, stringCloneSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using (hEnv 2 3 c sig sp (hConv.symm ▸ hLk) hSig hC)⟩)
      rw [hS3, hSym]; exact hL
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [v0, v1] => (match v0, v1 with | .int .w64 sret, .int .w64 src => abi.pre { (default : MachineRegs) with x8 := sret, x0 := src } | _, _ => ⌜False⌝)
        | _ => ⌜False⌝
      post := fun args rets => match args with
        | [v0, v1] => (match v0, v1 with | .int .w64 _, .int .w64 _ => (match rets with | [] => abi.post default default | _ => ⌜False⌝) | _, _ => ⌜False⌝)
        | _ => ⌜False⌝ }
  have hCore := abiCallOk_of_wpProgCall_ctx (spec := v4Spec) (tp := 0#64) (sym := 3) (ccId := 0)
    hLinked (by rw [hConv]; rfl) (show callConvToCallSig? rtStringClone_cc (stackOf 3) .sysv = some (CallSig.sret 1 (stackOf 3) .sysv) from rfl)
    fun args => by
      refine Entails.trans (sepConj_mono_left _ ctx_entails_emp) ?_; rw [emp_sepConj]
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · exact AtomSep.pure_elim False.elim
      · exact AtomSep.pure_elim False.elim
      · rcases v0 with ⟨w0, x0⟩ | _ | _ <;> try exact AtomSep.pure_elim False.elim
        cases w0 <;> try exact AtomSep.pure_elim False.elim
        rcases v1 with ⟨w1, x1⟩ | _ | _ <;> try exact AtomSep.pure_elim False.elim
        cases w1 <;> try exact AtomSep.pure_elim False.elim
        exact hWp x0 x1
      · exact AtomSep.pure_elim False.elim
  rw [hSym] at hCore
  exact AtomSep.AbiCallOk.conseq (Nat.le_of_eq hStack)
    (fun rb => by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]; exact hPre rb)
    (fun rb rb' => by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]; exact hPost rb rb') hCore

theorem string_clone_empty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (srcPtr sretPtr : BitVec 64) (dqHdr : Dfrac)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx (stringCloneEmptySpec srcPtr sretPtr dqHdr) := by
  let stackOf : SymId → Nat | 3 => 48 | _ => 0
  let ext := Arm64EnvCtx.empty (stringCloneSymAddr pl) rtStringClone_ccTable
  refine string_clone_v4_ok stackOf 0 ext _ hpl hctx rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
    (arm64ExtSound_empty _ _ stackOf) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro sret src; dsimp only [stringCloneEmptySpec]
  refine pure_sepConj_elim_left fun ⟨hSrc, hSret, _, _, _, _, _, hSretBd⟩ => ?_
  subst hSrc; subst hSret; sep_apply (ptsToUninit_split24 sret hSretBd)
  prog_inline; intro _ _; prog_enter; v5_vcgen

theorem string_clone_nonempty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcPtr srcBufPtr sretPtr : BitVec 64)
    (dqHdr dqBuf : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
      (stringCloneNonemptySpec m.Heap m.Block srcPtr srcBufPtr sretPtr dqHdr dqBuf bs physAvail slotsAvail m.mallocStackNeed) := by
  let stackOf : SymId → Nat | 0 => 0 | 1 => m.mallocStackNeed | 2 => 0 | _ => 48 + m.mallocStackNeed
  let shimV4 := mkV4GprSpec 1 0 0 (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp)
  let allocV4 := mkV4GprSpec 2 2 1
    (fun vs => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed).pre (regsOfGprList vs))
    (fun vs rs => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed).post (regsOfGprList vs) (regsOfGprList rs))
  let memcpyV4 := mkV4GprSpec 3 3 1
    (fun | [dst, src, n] => ⌜bs.length = n.toNat ∧ dst.toNat + bs.length ≤ 2 ^ 64 ∧ src.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst bs.length ∗ ptsTo src dqBuf bs | _ => ⌜False⌝)
    (fun | [dst, src, _], _ => ptsTo dst .full bs ∗ ptsTo src dqBuf bs | _, _ => ⌜False⌝)
  let ext := (((Arm64EnvCtx.empty (stringCloneSymAddr pl) rtStringClone_ccTable).withCall 0 1 shimV4).withCall 1 2 allocV4).withCall 2 3 memcpyV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty _ _ stackOf) rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (rust_no_alloc_shim_in_runtime_ctx hpl hctx)) rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm)) rfl (Nat.le_refl _)
      (fun rb => by
        rw [show aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] from rfl]; dsimp only [memcpyUninitSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_; rw [h1]; exact pure_sepConj_intro_left ⟨rfl, h1 ▸ h2, h1 ▸ h3⟩ (Entails.refl _))
      (fun rb _ => by rw [show aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] from rfl]; dsimp only [memcpyUninitSpec]; sep_cancel)
      (AbiCallOk.mono_ctx (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dqBuf bs hpl.sym_memcpy))
  refine string_clone_v4_ok stackOf m.mallocStackNeed ext _ hpl hctx rfl rfl (Nat.zero_le _) (Nat.le_refl _)
    (Nat.zero_le _) rfl rfl hExt (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro sret src; dsimp only [stringCloneNonemptySpec]
  refine pure_sepConj_elim_left fun ⟨hSrc, hSret, _, _, _, _, _, hSretBd, _, hBufBd, hPos, hMax, hPhys, hSlots⟩ => ?_
  subst hSrc; subst hSret
  have hLenLt : bs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hMax max_malloc_req_lt_pow63) (by decide)
  have hLenToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by simp; omega
  have hLenNe : BitVec.ofNat 64 bs.length ≠ 0#64 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  sep_apply (ptsToUninit_split24 sret hSretBd)
  prog_inline; intro _ _; prog_enter; v5_vcgen [hLenNe]; prog_ext_call! => _; v5_vcgen
  prog_ext_call! => newPtr
  · dsimp only [regsOfGprList]; rw [hLenToNat]; exact ⟨hPos, hMax, by decide, by simpa using hPos, hPhys, hSlots⟩
  dsimp only [regsOfGprList]; rw [hLenToNat]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
    newPtr.toNat + bs.length ≤ USER_VA_LIMIT ∧ newPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ => ?_)
  v5_vcgen [hNewNe]
  prog_ext_call! => _r; v5_vcgen
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hNewNe, hNewAl, hNewVa, hNewBd⟩ ?_
  change _ ⊢ ptsTo (src + 8#64) dqHdr (Val.encodeLE .w64 (.int .w64 srcBufPtr)) ∗
    ptsTo (src + 16#64) dqHdr (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length))) ∗
    ptsTo srcBufPtr dqBuf bs ∗ ptsTo sret .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length))) ∗
    ptsTo (sret + 8#64) .full (Val.encodeLE .w64 (.int .w64 newPtr)) ∗
    ptsTo (sret + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length))) ∗ _
  sep_perm

end LibsignalBinary.Proofs.Runtime.AllocShims
