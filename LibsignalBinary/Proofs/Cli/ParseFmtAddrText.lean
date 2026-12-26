/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseFmtPath
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseAddrTextDecomp

/-!
# `libsignal_cli::stores::address_text` (`Cli.ParseFmtAddrText`)

Proves `0-sorry` layout-independent contracts for `stores::address_text` (`85i`, ProofLib V5) in
[LibsignalBinary](../../../README.md), unified over any `CliAllocIface` (`MallocngIface` or
pooled `DeserHeap0`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmtAddrText

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs
  SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rawVecMinNonZeroCap rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step reallocPhysCost_le_io_step
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  decimalBytes decimalBytes_length_pos decimalBytes_u8_length_le_three
  addressTextBytes CliAddressRef CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS addressTextSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  unifiedDoReserveFreshSpec unifiedDoReserveGrowSpec
  cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom cliDoReserveAtom cliFinishGrowAtom
  ofNat64_ne_zero reaches_pull_pure_4 ptsToU64_pair_eq le128_append64
  decPhysGen decSlotsGen unifiedDecimalSpec stores_decimal_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (grow_u8_bounds)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm wpOps wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch allocaRes
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (
  MidProg CallHandler midArch wpProgCall wpProgCall_ext
  wpOps_midCall wpTerm_midTailCall wpFnTerm_of_call_imp wpFnTerm_midArch_to_env
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty prog_link_sound
  machCallWp machEnvCtx_fnSpecAt fnSpecAt_of_abiCallOk_gpr midAllocaRes_arm64_eq
)
open GeneratedLean.VDec.CliV5ParseAddrTextDecomp (
  cliParseAddrText_ccTable cliParseAddrText_hints cliParseAddrText_l2 cliParseAddrText_lowerSoundWith_tailAlloc
)

abbrev addressTextAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hplR : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hplR hrt hm)
    (fun ptr bs oreq pa sa => rust_realloc_in_runtime_ctx m ptr bs oreq pa sa hplR hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hplR hrt hm)

private theorem rawVecGrowCapGen_u8_pos {n : Nat} (hn : 1 ≤ n) :
    rawVecGrowCapGen 1 n (n + 1) = Nat.max 8 (2 * n) := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

@[expose] def addrTextStep12Phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  if nameLen = 0 then A.allocPhys 8
  else A.allocPhys nameLen + A.reallocPhys (Nat.max 8 (2 * nameLen))

@[expose] def addrTextStep12Slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  if nameLen = 0 then A.allocSlots 8
  else A.allocSlots nameLen + A.reallocSlots (Nat.max 8 (2 * nameLen))

@[expose] def addrTextTotalPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  addrTextStep12Phys A nameLen + A.allocPhys 8

@[expose] def addrTextTotalSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  addrTextStep12Slots A nameLen + A.allocSlots 8

@[expose] def unifiedAddressTextSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = addrPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      addrTextTotalPhys A nameBytes.length ≤ physAvail ∧ addrTextTotalSlots A nameBytes.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full (addressTextBytes nameBytes devId) ∗
    CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
    A.Heap (physAvail - addrTextTotalPhys A nameBytes.length) (slotsAvail - addrTextTotalSlots A nameBytes.length)

#derive_abi_frames unifiedAddressTextSpec

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 0x8000000000000000#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact pure_sepConj_elim_left h

private def addrTextSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr cliDoReserveAtom.id
  | 5 => pl.atomAddr decimalAtom.id
  | 6 => pl.symAddr rustDeallocSym
  | _ => pl.atomAddr addressTextAtom.id

private def addrTextStackOf (allocSN reallocSN freeSN : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => allocSN
  | 3 => 0
  | 4 => 112 + Nat.max 64 (Nat.max allocSN reallocSN)
  | 5 => 912 + Nat.max 64 (Nat.max allocSN reallocSN)
  | 6 => freeSN
  | _ => 1024 + Nat.max 64 (Nat.max allocSN (Nat.max reallocSN freeSN))

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  exact BitVec.add_zero _

private theorem uninit_of_vecData (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := ptr) (m := bs.length) (n := cap - bs.length) (by omega),
      show bs.length + (cap - bs.length) = cap by omega]
  exact Entails.rfl

private theorem local_matchGprList_map (xs : List (BitVec 64)) (f : List (BitVec 64) → SepProp) :
    matchGprList xs.length (xs.map (Val.int .w64)) f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (fun ys => f (x :: ys))

private theorem local_false_elim {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q :=
  Entails.trans (by sep_cancel : (⌜False⌝ : SepProp) ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)

private theorem local_matchGprList_0 {vs : List Val} {f : List (BitVec 64) → SepProp} :
    matchGprList 0 vs f ⊢ ⌜vs = []⌝ ∗ f [] := by
  cases vs with
  | nil => exact pure_sepConj_intro_left rfl Entails.rfl
  | cons v vs => exact local_false_elim

private theorem local_matchGprList_1 {vs : List Val} {f : List (BitVec 64) → SepProp} :
    matchGprList 1 vs f ⊢ ∃ₛ r0 : BitVec 64, ⌜vs = [.int .w64 r0]⌝ ∗ f [r0] := by
  cases vs with
  | nil => exact local_false_elim
  | cons v rest =>
    cases v with
    | int w x =>
      cases w with
      | w64 =>
        cases rest with
        | nil =>
          dsimp only [matchGprList]
          exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
            (sepExists_intro (fun r0 => ⌜[Val.int .w64 x] = [Val.int .w64 r0]⌝ ∗ f [r0]) x)
        | cons _ _ => exact local_false_elim
      | _ => exact local_false_elim
    | _ => exact local_false_elim

private theorem wpMidOps_call_ext_gpr0 {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp}
    {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp} {xs : List (BitVec 64)}
    (hCh : ∀ args cont, ch sym cc args cont =
      wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o) sym cc args cont)
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) (lm := .erased) ?_
  rw [hCh]
  refine wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]
    refine Entails.trans (sepConj_mono_left F local_matchGprList_0) ?_
    rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

private theorem wpMidOps_call_ext_gpr1 {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp}
    {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp} {xs : List (BitVec 64)}
    (hCh : ∀ args cont, ch sym cc args cont =
      wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o) sym cc args cont)
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (midArch arm64V4Arch ch) .erased ext cfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) (lm := .erased) ?_
  rw [hCh]
  refine wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]
    refine Entails.trans (sepConj_mono_left F local_matchGprList_1) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

private theorem wpMidTerm_tailCall_alloc_ext_gpr0_bupd {onExit : ProcessOutcome → Prop}
    {ch : CallHandler SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {allocas : List ProofLib.V4.AllocaSlot} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {blkId : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {Pre F : SepProp}
    {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp} {xs : List (BitVec 64)}
    (hCh : ∀ args cont, ch sym cc args cont =
      |==> (allocaRes allocas ab ∗
        wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o) sym cc args cont))
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (allocaRes allocas ab ∗ (preFn xs ∗ F)))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ ProofLib.V4.wpTerm (midArch arm64V4Arch ch) .erased ext blkId jump post tailPost
      (.tailCall sym cc argVars) env := by
  refine wpTerm_midTailCall (A := arm64V4Arch) (lm := .erased) ?_
  rw [hCh]
  refine Entails.trans hPre (AtomSep.bupd_mono (sepConj_mono_right _ ?_))
  refine wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) rfl hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]; exact Entails.rfl
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, local_matchGprList_map]
    refine Entails.trans (sepConj_mono_left F local_matchGprList_0) ?_
    rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

theorem stores_address_text_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h16384 : 16384 ≤ A.maxReq)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  let maxCallee : Nat :=
    912 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  let stackOf := addrTextStackOf A.allocStackNeed A.reallocStackNeed A.freeStackNeed
  let shimV4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 0 0 (gprPre rustNoAllocShimSpec) (gprPost rustNoAllocShimSpec)
  let mkAllocV4 (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 3 2 1
      (gprPre (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed))
      (gprPost (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed))
  let mkMemcpyV4 (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
    mkV4GprSpec 4 3 1 (gprPre (memcpyUninitSpec dq bs)) (gprPost (memcpyUninitSpec dq bs))
  let mkFreshV4 (selfPtr oldPtr : BitVec 64) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 5 5 0 (gprPre (unifiedDoReserveFreshSpec A selfPtr oldPtr 1 1 pa sa))
      (gprPost (unifiedDoReserveFreshSpec A selfPtr oldPtr 1 1 pa sa))
  let mkGrowV4 (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 5 5 0 (gprPre (unifiedDoReserveGrowSpec A selfPtr oldPtr 1 1 oldCap bs pa sa))
      (gprPost (unifiedDoReserveGrowSpec A selfPtr oldPtr 1 1 oldCap bs pa sa))
  let mkDecV4 (outPtr : BitVec 64) (id : BitVec 32) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 6 2 0 (gprPre (unifiedDecimalSpec A outPtr id pa sa))
      (gprPost (unifiedDecimalSpec A outPtr id pa sa))
  let mkDeallocV4 (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 7 3 0 (gprPre (unifiedRdlDeallocNoRefundSpec A.Heap A.Block ptr req pa sa A.freeStackNeed))
      (gprPost (unifiedRdlDeallocNoRefundSpec A.Heap A.Block ptr req pa sa A.freeStackNeed))
  let ext : Arm64EnvCtx :=
    { symAddr := addrTextSymAddr pl
      callConvs := cliParseAddrText_ccTable
      calls := fun s cId sp =>
        (s = 1 ∧ cId = 2 ∧ sp = shimV4) ∨
        (s = 2 ∧ cId = 3 ∧ ∃ pa sa, sp = mkAllocV4 pa sa) ∨
        (s = 3 ∧ cId = 4 ∧ ∃ dq bs, sp = mkMemcpyV4 dq bs) ∨
        (s = 4 ∧ cId = 5 ∧
          ((∃ selfPtr oldPtr pa sa, sp = mkFreshV4 selfPtr oldPtr pa sa) ∨
           (∃ selfPtr oldPtr oldCap bs pa sa, sp = mkGrowV4 selfPtr oldPtr oldCap bs pa sa))) ∨
        (s = 5 ∧ cId = 6 ∧ ∃ outPtr id pa sa, sp = mkDecV4 outPtr id pa sa) ∨
        (s = 6 ∧ cId = 7 ∧ ∃ ptr req pa sa, sp = mkDeallocV4 ptr req pa sa)
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩ | ⟨rfl, rfl, dq, bs, rfl⟩ |
      ⟨rfl, rfl, hDr⟩ | ⟨rfl, rfl, outPtr, id, pa, sa, rfl⟩ | ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hcc : cc = aapcs64CallConv 0 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt)
    · have hcc : cc = aapcs64CallConv 2 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 A.allocStackNeed .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (A.alloc_ok pa sa)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq bs hsym_mc))
    · have hcc : cc = aapcs64CallConv 5 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 5 0 (112 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)) .sysv :=
        Option.some.inj hSig.symm; subst hsig
      rcases hDr with ⟨selfPtr, oldPtr, pa, sa, rfl⟩ | ⟨selfPtr, oldPtr, oldCap, bs, pa, sa, rfl⟩
      · exact fnSpecAt_of_abiCallOk_gpr
          (by dsimp only [unifiedDoReserveFreshSpec]; simp only [Nat.max_def]; split_ifs <;> omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cli_do_reserve_fresh_code_gen_ok A selfPtr oldPtr 1 1 pa sa hpl_rt hno_ven hdr hfg hrt)
      · exact fnSpecAt_of_abiCallOk_gpr
          (by dsimp only [unifiedDoReserveGrowSpec]; simp only [Nat.max_def]; split_ifs <;> omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr 1 1 oldCap bs pa sa hno_ven hdr hfg)
    · have hcc : cc = aapcs64CallConv 2 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 0 (912 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)) .sysv :=
        Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (stores_decimal_code_gen_ok A (by omega) outPtr id pa sa hpl_rt hno_ven hdec hdr hfg hrt)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 0 A.freeStackNeed .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (A.dealloc_ok ptr req pa sa)
  have hVen : ctx ⊢ AtomVeneersLoaded addressTextAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hno_ven addressTextAtom.id))
  have hEmptySound := prog_link_sound (tp := 0#64) (arm64ProgLinked_empty hExtSound)
  let ch (ab : ProofLib.V4.AllocaId → BitVec 64) : CallHandler SepProp :=
    fun sym ccId args k =>
      if sym = 6 then
        |==> (allocaRes cliParseAddrText_l2.allocas ab ∗
          machCallWp onExit ctx ext stackOf .sysv sym ccId args k)
      else
        machCallWp onExit ctx ext stackOf .sysv sym ccId args k
  let chProg (ab : ProofLib.V4.AllocaId → BitVec 64) : CallHandler SepProp :=
    fun sym ccId args k =>
      if sym = 6 then
        |==> (allocaRes cliParseAddrText_l2.allocas ab ∗
          wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k)
      else
        wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k
  let envCtxOf (ab : ProofLib.V4.AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := addrTextSymAddr pl
      callConvs := cliParseAddrText_ccTable
      calls := fun sym ccId spec => ∀ args, spec.pre args ⊢ ch ab sym ccId args (spec.post args)
      callsInd := fun _ _ _ => False }
  have hLower := cliParseAddrText_lowerSoundWith_tailAlloc onExit pl ctx envCtxOf maxCallee
    (fun d => stackOf d.sym) (fun d => stackOf d.sym) hcode hVen
    (by
      intro d hd
      simp only [cliParseAddrText_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [stackOf, addrTextStackOf, maxCallee]; simp only [Nat.max_def]; split_ifs <;> omega))
    (by
      intro d hd
      simp only [cliParseAddrText_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      dsimp only [stackOf, addrTextStackOf, maxCallee, cliParseAddrText_hints]; simp only [Nat.max_def]; split_ifs <;> omega)
    (by
      intro ab desc calleeCc sig spec _ hmem hLook hSig hCall
      simp only [cliParseAddrText_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [envCtxOf, ch] at hLook hSig hCall ⊢
         first | rw [resolveTarget_sym_zero] | rw [resolveTarget_atom_zero]
         exact ⟨rfl, machEnvCtx_fnSpecAt hLook hSig (fun args => by
           have := hCall args; rwa [ite_eq_right (by decide)] at this)⟩))
    (by
      intro ab desc calleeCc sig spec _ hmem hLook hSig hCall
      simp only [cliParseAddrText_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      dsimp only [envCtxOf, ch] at hLook hSig hCall ⊢
      have hCall' : ∀ args, spec.pre args ⊢ |==> (allocaRes cliParseAddrText_l2.allocas ab ∗
          machCallWp onExit ctx ext stackOf .sysv 6 7 args (spec.post args)) := by
        intro args; have := hCall args; rwa [ite_eq_left rfl] at this
      rw [resolveTarget_sym_zero]
      exact ⟨rfl,
        { cc := 7
          pre := fun vs => machCallWp onExit ctx ext stackOf .sysv 6 7 vs (spec.post vs)
          post := spec.post },
        hCall', fun _ _ => Entails.rfl,
        machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf)
          (sym := 6) (ccId := 7) hLook hSig (fun _ => Entails.rfl)⟩)
  let targetSpec :=
    unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
  let v4Target : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0 (gprPre targetSpec) (gprPost targetSpec)
  refine AbiCallOk.conseq
    (by change 112 + (912 + _) ≤ 1088 + _; omega)
    (fun rb => by
      change targetSpec.pre rb ⊢ matchGprList 2 ([Val.int .w64 rb.x0, Val.int .w64 rb.x1]) (gprPre targetSpec)
      dsimp only [matchGprList, gprPre, targetSpec, unifiedAddressTextSpec, regsOfGpr]
      exact Entails.rfl)
    (fun rb rb' => by
      change matchGprList 2 ([Val.int .w64 rb.x0, Val.int .w64 rb.x1])
          (fun xs => matchGprList 0 [] (gprPost targetSpec xs)) ⊢ targetSpec.post rb rb'
      dsimp only [matchGprList, gprPost, targetSpec, unifiedAddressTextSpec, regsOfGpr]
      exact Entails.rfl)
    (abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca (spec := v4Target) hLower ?_)
  intro args ab _
  dsimp only [v4Target, mkV4GprSpec]
  have hChLe : ProofLib.Core.V5.CallHandlerLe arm64V4Arch.logic (chProg ab) (ch ab) := by
    intro sym ccId vs k
    dsimp only [chProg, ch]
    split_ifs
    · exact AtomSep.bupd_mono (sepConj_mono_right _ (hEmptySound sym ccId vs k))
    · exact hEmptySound sym ccId vs k
  refine Entails.trans ?_
    (Entails.trans
      (wpFnTerm_of_call_imp arm64V4Arch .erased hChLe ext { tlsBase := 0#64 }
        cliParseAddrText_l2 ab (fun o _ => onExit o) (fun _ => Entails.rfl) (fun _ => Entails.rfl) args)
      (wpFnTerm_midArch_to_env arm64V4Arch .erased (ch ab) ext (envCtxOf ab) { tlsBase := 0#64 }
        cliParseAddrText_l2 ab _ _ (fun o _ => onExit o) rfl (fun _ _ _ h => h) (fun _ _ _ h => h.elim) args))
  rw [← midAllocaRes_arm64_eq]
  have hArgs2 : matchGprList 2 args (gprPre targetSpec) ⊢
      ∃ₛ x0 : BitVec 64, ∃ₛ x1 : BitVec 64,
        ⌜args = [.int .w64 x0, .int .w64 x1]⌝ ∗ gprPre targetSpec [x0, x1] := by
    rcases args with _ | ⟨v0, rest⟩
    · exact local_false_elim
    · cases v0 with
      | int w0 x0 =>
        cases w0 with
        | w64 =>
          rcases rest with _ | ⟨v1, rest2⟩
          · exact local_false_elim
          · cases v1 with
            | int w1 x1 =>
              cases w1 with
              | w64 =>
                cases rest2 with
                | nil =>
                  dsimp only [matchGprList]
                  exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
                    (Entails.trans
                      (sepExists_intro (fun y1 => ⌜[Val.int .w64 x0, Val.int .w64 x1] = [Val.int .w64 x0, Val.int .w64 y1]⌝ ∗ gprPre targetSpec [x0, y1]) x1)
                      (sepExists_intro (fun y0 => ∃ₛ y1, ⌜[Val.int .w64 x0, Val.int .w64 x1] = [Val.int .w64 y0, Val.int .w64 y1]⌝ ∗ gprPre targetSpec [y0, y1]) x0))
                | cons _ _ => exact local_false_elim
              | _ => exact local_false_elim
            | _ => exact local_false_elim
        | _ => exact local_false_elim
      | _ => exact local_false_elim
  refine Entails.trans (sepConj_mono_left _ hArgs2) ?_; clear hArgs2
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun x0 => sepExists_elim fun x1 => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hArgsEq => ?_
  subst hArgsEq
  dsimp only [matchGprList, gprPre, targetSpec, unifiedAddressTextSpec, regsOfGpr]
  refine Entails.trans (by sep_cancel : _ ⊢ ⌜x0 = sretPtr ∧ x1 = addrPtr ∧
    sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
    addrTextTotalPhys A nameBytes.length ≤ physAvail ∧
    addrTextTotalSlots A nameBytes.length ≤ slotsAvail⌝ ∗
    (ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
      A.Heap physAvail slotsAvail ∗
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddrText_l2.allocas ab)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret24, hnm8180, hphys, hslots⟩ => ?_
  subst x0 x1
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  let decBs := decimalBytes devId.toNat
  have hdec_pos : 1 ≤ decBs.length := decimalBytes_length_pos devId.toNat
  have hdec_le3 : decBs.length ≤ 3 := decimalBytes_u8_length_le_three devId.isLt
  have halen : (addressTextBytes nameBytes devId).length = nameBytes.length + 1 + decBs.length := by
    dsimp [addressTextBytes, decBs]; simp [Nat.add_assoc]; omega
  have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdec_nat : (BitVec.ofNat 64 decBs.length).toNat = decBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbit63 : BitVec.ofNat 64 nameBytes.length &&& 0x8000000000000000#64 = 0#64 :=
    bit63_zero_of_lt (by rw [hnm_nat]; omega)
  have hlen1_bv : BitVec.ofNat 64 nameBytes.length + 1#64 = BitVec.ofNat 64 (nameBytes.length + 1) := by bv_omega
  have htot_bv : BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length =
      BitVec.ofNat 64 (addressTextBytes nameBytes devId).length := by rw [halen]; bv_omega
  have hdev_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId := by
    clear decBs hdec_pos hdec_le3 halen hdec_nat htot_bv; revert devId; decide
  have hdev_nat : (BitVec.zeroExtend 32 devId).toNat = devId.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := devId.isLt; omega)]
  have hdec_lt : (BitVec.zeroExtend 32 devId).toNat < 10 ^ 8 := by rw [hdev_nat]; have := devId.isLt; omega
  have hdec_p_eq : decPhysGen A (BitVec.zeroExtend 32 devId).toNat = A.allocPhys 8 := by
    dsimp only [decPhysGen]; simp only [hdec_lt, ↓reduceIte]
  have hdec_s_eq : decSlotsGen A (BitVec.zeroExtend 32 devId).toNat = A.allocSlots 8 := by
    dsimp only [decSlotsGen]; simp only [hdec_lt, ↓reduceIte]
  have hUnpackRef :
      CliAddressRef A.Block addrPtr dqAddr nameBytes devId ⊢
        ∃ₛ addrCap : Nat, ∃ₛ addrBufPtr : BitVec 64,
          ⌜addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ addrPtr.toNat + 24 ≤ 2 ^ 64 ∧
            nameBytes.length ≤ addrCap ∧ addrCap < 2 ^ 63 ∧
            addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + addrCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
          ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
          ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
          (if addrCap = 0 then emp
           else ptsTo addrBufPtr dqAddr nameBytes ∗
             (if dqAddr = .full then
                ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
                A.Block addrBufPtr addrCap
              else emp)) ∗
          ptsToU8 (addrPtr + 24#64) dqAddr devId := by
    dsimp only [CliAddressRef, RustVecU8Own]
    refine pure_sepConj_elim_left fun haddr32 => ?_
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun addrCap => sepExists_elim fun addrBufPtr => ?_
    refine entails_pure_left_pair fun ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ addrCap)
    refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
    exact pure_sepConj_intro_left ⟨haddr32, haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hUnpackRef)) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun addrCap => sepExists_elim fun addrBufPtr => ?_
  refine Entails.trans (by sep_cancel : _ ⊢
      ⌜addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ addrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        nameBytes.length ≤ addrCap ∧ addrCap < 2 ^ 63 ∧
        addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + addrCap ≤ 2 ^ 64⌝ ∗
      (ptsToUninit sretPtr 24 ∗
        ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
        ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        (if addrCap = 0 then emp
         else ptsTo addrBufPtr dqAddr nameBytes ∗
           (if dqAddr = .full then
              ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
              A.Block addrBufPtr addrCap
            else emp)) ∗
        ptsToU8 (addrPtr + 24#64) dqAddr devId ∗ A.Heap physAvail slotsAvail ∗
        ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddrText_l2.allocas ab)) ?_
  refine pure_sepConj_elim_left fun ⟨haddr32, haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ => ?_
  dsimp only [ProofLib.Core.V5.midAllocaRes, cliParseAddrText_l2]
  prog_alloca_split (ab 0) into [8, 8, 8, 24]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
        ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        (if addrCap = 0 then emp
         else ptsTo addrBufPtr dqAddr nameBytes ∗
           (if dqAddr = .full then
              ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
              A.Block addrBufPtr addrCap
            else emp)) ∗
        ptsToU8 (addrPtr + 24#64) dqAddr devId ∗ A.Heap physAvail slotsAvail))
    (by sep_cancel) ?_
  refine pure_sepConj_elim_left fun hab48 => ?_
  have hab0_16 : (ab 0).toNat + 16 ≤ 2 ^ 64 := by omega
  have hab24_24 : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let postK : List Val → SepProp := fun rets =>
    |==> (allocaRes cliParseAddrText_l2.allocas ab ∗
      matchGprList 0 rets (gprPost targetSpec [sretPtr, addrPtr]))
  let tailPostK : List Val → SepProp := fun rets =>
    |==> matchGprList 0 rets (gprPost targetSpec [sretPtr, addrPtr])
  -- Shared block 7 post-reserve continuation: write `'.'`, call `decimal`, `memcpy`, write sret, tail-call `dealloc`.
  have hB7_after : ∀ (cap1 : Nat) (ptr1 oldPtr : BitVec 64),
      cap1 = Nat.max 8 (2 * nameBytes.length) →
      nameBytes.length + 1 ≤ cap1 → 8 ≤ cap1 → cap1 ≤ 16384 →
      ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 8#64) .full ptr1 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗
        ptsToUninit sretPtr 24 ∗
        CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
        ptsTo ptr1 .full nameBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 nameBytes.length) (cap1 - nameBytes.length) ∗
        A.Block ptr1 cap1 ∗
        A.Heap (physAvail - addrTextStep12Phys A nameBytes.length)
          (slotsAvail - addrTextStep12Slots A nameBytes.length)) ⊢
      wpOps (midArch arm64V4Arch (chProg ab))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (cliParseAddrText_l2.blocks[7].ops.drop 17)
        ([.int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 8#64), .int .w64 8#64, .int .w64 (ab 0),
          .int .w64 1#64, .int .w32 1#32, .int .w64 1#64, .int .w32 1#32, .int .w64 1#64, .int .w32 1#32,
          .int .w64 (BitVec.ofNat 64 nameBytes.length), .int .w64 0#64, .int .w64 (ab 0),
          .int .w64 oldPtr, .int .w64 addrPtr, .int .w64 sretPtr,
          .int .w64 (BitVec.ofNat 64 nameBytes.length)])
        (fun env' => ProofLib.V4.wpTerm
          (midArch arm64V4Arch (chProg ab))
          .erased ext 7
          (wpBlockTerm (midArch arm64V4Arch (chProg ab))
            .erased ext { tlsBase := 0#64 } cliParseAddrText_l2 ab postK tailPostK (fun o _ => onExit o))
          postK tailPostK (.condBr 0 13 [2, 43, 5, 9] 8 [2, 43, 5, 9]) env') := by
    intro cap1 ptr1 oldPtr hcap1_eq hcap1_ge hcap1_8 hcap1_le hp1_ne hp1_bnd
    rw [show cap1 - nameBytes.length = 1 + (cap1 - (nameBytes.length + 1)) by omega,
        ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 nameBytes.length) (m := 1) (by omega)]
    dsimp only [CliAddressRef]
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜addrPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 8#64) .full ptr1 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        RustVecU8Own A.Block addrPtr dqAddr nameBytes ∗ ptsToU8 (addrPtr + 24#64) dqAddr devId ∗
        ptsTo ptr1 .full nameBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 nameBytes.length) 1 ∗
        ptsToUninit ((ptr1 + BitVec.ofNat 64 nameBytes.length) + 1#64) (cap1 - (nameBytes.length + 1)) ∗
        A.Block ptr1 cap1 ∗
        A.Heap (physAvail - addrTextStep12Phys A nameBytes.length)
          (slotsAvail - addrTextStep12Slots A nameBytes.length))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    prog_steps_block
    have hdot_join : (ptsTo ptr1 .full nameBytes ∗
        ptsTo (ptr1 + BitVec.ofNat 64 nameBytes.length) .full
          (ProofLib.V4.Val.encodeLE .w8 (.int .w8 0x2e#8))) =
        ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) := by
      dsimp only [ProofLib.V4.Val.encodeLE]
      exact (ptsTo_append (by simp; omega)).symm
    have href_pack : (RustVecU8Own A.Block addrPtr dqAddr nameBytes ∗ ptsToU8 (addrPtr + 24#64) dqAddr devId) ⊢
        CliAddressRef A.Block addrPtr dqAddr nameBytes devId :=
      pure_sepConj_intro_left haddr32 Entails.rfl
    rw [show (ptr1 + BitVec.ofNat 64 nameBytes.length) + 1#64 = ptr1 + BitVec.ofNat 64 (nameBytes.length + 1) by
      rw [BitVec.add_assoc, hlen1_bv], hlen1_bv]
    refine wpMidOps_call_ext_gpr0
      (xs := [ab 0 + 24#64, BitVec.zeroExtend 64 devId])
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 8#64) .full ptr1 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (nameBytes.length + 1)) ∗
        ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
        ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (cap1 - (nameBytes.length + 1)) ∗
        A.Block ptr1 cap1)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 24#64, BitVec.zeroExtend 32 devId,
        physAvail - addrTextStep12Phys A nameBytes.length,
        slotsAvail - addrTextStep12Slots A nameBytes.length, rfl⟩)))))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedDecimalSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ptsToU64]
        sep_rw [Entails.of_eq hdot_join]
        sep_rw [href_pack]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, hdev_trunc, hab24_24,
           by rw [hdec_p_eq]; dsimp only [addrTextTotalPhys] at hphys; omega,
           by rw [hdec_s_eq]; dsimp only [addrTextTotalSlots] at hslots; omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    dsimp only [gprPost, unifiedDecimalSpec, regsOfGpr]
    rw [hdec_p_eq, hdec_s_eq, hdev_nat]
    dsimp only [RustVecU8Own]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun decCap => sepExists_elim fun decPtr => ?_
    rw [AtomSep.sepConj_assoc]
    refine entails_pure_left_pair fun ⟨_, hdec_le_dcap, hdcap63, hdp_ne, hdp_bnd⟩ => ?_
    change decBs.length ≤ decCap at hdec_le_dcap
    have hdcap_ne : decCap ≠ 0 := by omega
    simp only [hdcap_ne, ↓reduceIte]
    rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega,
        show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by bv_omega]
    prog_steps_block
    have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (nameBytes.length + 1) =
        BitVec.ofNat 64 (cap1 - (nameBytes.length + 1)) := by bv_omega
    rw [hrem_bv]
    have hcap1_fits : nameBytes.length + 1 + decBs.length ≤ cap1 := by
      rw [hcap1_eq]; change _ ≤ max 8 (2 * nameBytes.length); omega
    have hnot_ugt : (BitVec.ofNat 64 (cap1 - (nameBytes.length + 1))).ult (BitVec.ofNat 64 decBs.length) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    prog_branch_false
    prog_enter; prog_steps_block
    have hdec_ne : BitVec.ofNat 64 decBs.length ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    prog_branch_false
    rw [show cap1 - (nameBytes.length + 1) = decBs.length + (cap1 - (addressTextBytes nameBytes devId).length) by omega,
        ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (m := decBs.length) (by omega)]
    prog_enter; prog_steps_block
    refine wpMidOps_call_ext_gpr1
      (xs := [ptr1 + BitVec.ofNat 64 (nameBytes.length + 1), decPtr, BitVec.ofNat 64 decBs.length])
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 8#64) .full ptr1 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (nameBytes.length + 1)) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 decCap) ∗
        ptsToU64 (ab 0 + 32#64) .full decPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 decBs.length) ∗
        ptsToUninit (decPtr + BitVec.ofNat 64 decBs.length) (decCap - decBs.length) ∗
        A.Block decPtr decCap ∗
        ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
        ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
        ptsToUninit ((ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) + BitVec.ofNat 64 decBs.length)
          (cap1 - (addressTextBytes nameBytes devId).length) ∗
        A.Block ptr1 cap1 ∗
        A.Heap (physAvail - addrTextStep12Phys A nameBytes.length - A.allocPhys 8)
          (slotsAvail - addrTextStep12Slots A nameBytes.length - A.allocSlots 8))
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, .full, decBs, rfl⟩))) rfl rfl
      (by
        dsimp only [gprPre, memcpyUninitSpec, regsOfGpr]
        have hdb_nat : (BitVec.ofNat 64 decBs.length).toNat = decBs.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hdb_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by bv_omega, by omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro _r0
    dsimp only [gprPost, memcpyUninitSpec, regsOfGpr]
    have hp_ab0 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ab 0 + 8#64) .full ptr1) =
        ptsTo (ab 0) .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) := by
      have h := ptsToU64_pair_eq (ab 0) (BitVec.ofNat 64 cap1) ptr1
      rw [← le128_append64] at h; exact h
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)]
    refine Entails.trans (by sep_rw [Entails.of_eq hp_ab0]; sep_cancel : _ ⊢
      ptsTo (ab 0) .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (nameBytes.length + 1)) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (ab 0 + 32#64) .full decPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 decBs.length) ∗
      ptsTo decPtr .full decBs ∗
      ptsToUninit (decPtr + BitVec.ofNat 64 decBs.length) (decCap - decBs.length) ∗
      A.Block decPtr decCap ∗
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
      ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
      ptsTo (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) .full decBs ∗
      ptsToUninit ((ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) + BitVec.ofNat 64 decBs.length)
        (cap1 - (addressTextBytes nameBytes devId).length) ∗
      A.Block ptr1 cap1 ∗
      A.Heap (physAvail - addrTextStep12Phys A nameBytes.length - A.allocPhys 8)
        (slotsAvail - addrTextStep12Slots A nameBytes.length - A.allocSlots 8)) ?_
    prog_steps_block
    have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
    prog_branch_false
    prog_enter; prog_steps_block
    have hjoin_at : (ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
        ptsTo (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) .full decBs) =
        ptsTo ptr1 .full (addressTextBytes nameBytes devId) := by
      dsimp only [addressTextBytes, decBs]
      conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
    have hhm_end := A.Heap_mono
      (pa' := physAvail - addrTextTotalPhys A nameBytes.length)
      (sa' := slotsAvail - addrTextTotalSlots A nameBytes.length)
      (pa := physAvail - addrTextStep12Phys A nameBytes.length - A.allocPhys 8)
      (sa := slotsAvail - addrTextStep12Slots A nameBytes.length - A.allocSlots 8)
      (by dsimp only [addrTextTotalPhys]; omega) (by dsimp only [addrTextTotalSlots]; omega)
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    have hsret_pair : ptsTo sretPtr .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) =
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (sretPtr + 8#64) .full ptr1) := by
      rw [le128_append64, ← ptsToU64_pair_eq]
    have hvec_out :
        (ptsTo sretPtr .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) ∗
          ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length)) ∗
          ptsTo ptr1 .full (addressTextBytes nameBytes devId) ∗
          ptsToUninit (ptr1 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)
            (cap1 - (addressTextBytes nameBytes devId).length) ∗
          A.Block ptr1 cap1) ⊢
        RustVecU8Own A.Block sretPtr .full (addressTextBytes nameBytes devId) := by
      rw [hsret_pair, htot_bv]
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ cap1)
      refine Entails.trans ?_ (sepExists_intro _ ptr1)
      simp only [show cap1 ≠ 0 by omega, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp1_ne, hp1_bnd⟩ (by sep_cancel)
    let abRes : SepProp :=
      ptsTo (ab 0) .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length)) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (ab 0 + 32#64) .full decPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 decBs.length)
    have hab_reclaim : abRes ⊢
        |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddrText_l2.allocas ab := by
      dsimp only [abRes, ptsToU64]
      have h0 := ptsTo_uninit_of_full (ab 0) (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1))
      have h16 := ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 (BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length))
      have h24 := ptsTo_uninit_of_full (ab 0 + 24#64) (leBytes64 (BitVec.ofNat 64 decCap))
      have h32 := ptsTo_uninit_of_full (ab 0 + 32#64) (leBytes64 decPtr)
      have h40 := ptsTo_uninit_of_full (ab 0 + 40#64) (leBytes64 (BitVec.ofNat 64 decBs.length))
      rw [show (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)).length = 16 from rfl] at h0
      rw [show (leBytes64 (BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length)).length = 8 from rfl] at h16
      rw [show (leBytes64 (BitVec.ofNat 64 decCap)).length = 8 from rfl] at h24
      rw [show (leBytes64 decPtr).length = 8 from rfl] at h32
      rw [show (leBytes64 (BitVec.ofNat 64 decBs.length)).length = 8 from rfl] at h40
      refine Entails.trans (AtomSep.bupd_sep_pair h0
        (AtomSep.bupd_sep_pair h16 (AtomSep.bupd_sep_pair h24 (AtomSep.bupd_sep_pair h32 h40))))
        (AtomSep.bupd_mono ?_)
      simp only [ProofLib.Core.V5.midAllocaRes, cliParseAddrText_l2]
      refine pure_sepConj_intro_left hab48 ?_
      change _ ⊢ ptsToUninit (ab 0) 48 ∗ emp
      rw [show (48 : Nat) = 16 + 32 from rfl, ptsToUninit_add (addr := ab 0) (m := 16) (n := 32) (by decide),
          show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 24) (by decide),
          show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (addr := (ab 0 + 16#64) + 8#64) (m := 8) (n := 16) (by decide),
          show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (addr := ((ab 0 + 16#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide),
          show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 by bv_omega,
          show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega,
          show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 by bv_omega]
      sep_cancel
    refine wpMidTerm_tailCall_alloc_ext_gpr0_bupd
      (xs := [decPtr, BitVec.ofNat 64 decCap, 1#64])
      (F := RustVecU8Own A.Block sretPtr .full (addressTextBytes nameBytes devId) ∗
        CliAddressRef A.Block addrPtr dqAddr nameBytes devId)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_left rfl])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, decPtr, decCap,
        physAvail - addrTextTotalPhys A nameBytes.length,
        slotsAvail - addrTextTotalSlots A nameBytes.length, rfl⟩)))))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedRdlDeallocNoRefundSpec, regsOfGpr]
        rw [show (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) + BitVec.ofNat 64 decBs.length =
            ptr1 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length by rw [BitVec.add_assoc, htot_bv]]
        sep_rw [Entails.of_eq hjoin_at]
        sep_rw [hhm_end]
        refine Entails.trans (Q :=
          abRes ∗
          ((ptsTo decPtr .full decBs ∗ ptsToUninit (decPtr + BitVec.ofNat 64 decBs.length) (decCap - decBs.length)) ∗
          ((ptsTo sretPtr .full (leBytes128 (ptr1 ++ BitVec.ofNat 64 cap1)) ∗
            ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length)) ∗
            ptsTo ptr1 .full (addressTextBytes nameBytes devId) ∗
            ptsToUninit (ptr1 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)
              (cap1 - (addressTextBytes nameBytes devId).length) ∗
            A.Block ptr1 cap1) ∗
          (A.Block decPtr decCap ∗
            A.Heap (physAvail - addrTextTotalPhys A nameBytes.length)
              (slotsAvail - addrTextTotalSlots A nameBytes.length) ∗
            CliAddressRef A.Block addrPtr dqAddr nameBytes devId))))
          (by dsimp only [abRes]; sep_cancel) ?_
        have hab_reclaim' : abRes ⊢ |==> allocaRes cliParseAddrText_l2.allocas ab := by
          rw [← midAllocaRes_arm64_eq]; exact hab_reclaim
        refine Entails.trans (AtomSep.bupd_sep_pair hab_reclaim'
          (AtomSep.bupd_sep_pair (uninit_of_vecData decPtr decCap decBs hdec_le_dcap (by omega))
            (Entails.trans (sepConj_mono_left _ hvec_out) (AtomSep.bupd_intro _))))
          (AtomSep.bupd_mono ?_)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdp_ne⟩ Entails.rfl)))
        sep_cancel)
      (by
        dsimp only [tailPostK, matchGprList, gprPost, targetSpec, unifiedAddressTextSpec,
          unifiedRdlDeallocNoRefundSpec, regsOfGpr]
        exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _))
  -- Main entry: B0 -> B3 -> (B4 | B5 -> B6) -> B7 -> hB7_after.
  prog_enter; prog_steps_block; prog_branch_true
  prog_enter; prog_steps_block
  by_cases hnm0 : nameBytes.length = 0
  · have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0
    subst hnm_nil
    simp only [List.length_nil] at hphys hslots hB7_after hlen1_bv htot_bv hnm_nat ⊢
    prog_branch_false
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
    have hst12_0p : addrTextStep12Phys A 0 = A.allocPhys 8 := rfl
    have hst12_0s : addrTextStep12Slots A 0 = A.allocSlots 8 := rfl
    have hst12_0_le_p : A.allocPhys 8 ≤ physAvail := by dsimp only [addrTextTotalPhys] at hphys; omega
    have hst12_0_le_s : A.allocSlots 8 ≤ slotsAvail := by dsimp only [addrTextTotalSlots] at hslots; omega
    have href_repack0 :
        (ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
          ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
          ptsToU64 (addrPtr + 16#64) dqAddr 0#64 ∗
          (if addrCap = 0 then emp
           else ptsTo addrBufPtr dqAddr [] ∗
             (if dqAddr = .full then ptsToUninit (addrBufPtr + 0#64) (addrCap - 0) ∗ A.Block addrBufPtr addrCap else emp)) ∗
          ptsToU8 (addrPtr + 24#64) dqAddr devId) ⊢
        CliAddressRef A.Block addrPtr dqAddr [] devId := by
      dsimp only [CliAddressRef, RustVecU8Own]
      refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ addrCap)
      refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
      exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
    refine wpMidOps_call_ext_gpr0
      (xs := [ab 0, 0#64, 1#64, 1#64, 1#64])
      (F := ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsToUninit (ab 0 + 24#64) 24 ∗
        ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr [] devId)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨ab 0, 1#64, physAvail, slotsAvail, rfl⟩⟩))))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedDoReserveFreshSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ptsToU64]
        rw [show (0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat = 1 from rfl, hcap8, Nat.one_mul]
        refine Entails.trans (Q :=
          (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 1#64) ∗ A.Heap physAvail slotsAvail) ∗
          (ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24) ∗
          (ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
            ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
            ptsToU64 (addrPtr + 16#64) dqAddr 0#64 ∗
            (if addrCap = 0 then emp
             else ptsTo addrBufPtr dqAddr [] ∗
               (if dqAddr = .full then ptsToUninit (addrBufPtr + 0#64) (addrCap - 0) ∗ A.Block addrBufPtr addrCap else emp)) ∗
            ptsToU8 (addrPtr + 24#64) dqAddr devId))
          (by dsimp only [ptsToU64]; sep_cancel) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ href_repack0)) ?_
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, hab0_16, rfl, rfl, by decide, by decide, by decide, by omega, hst12_0_le_p, hst12_0_le_s⟩ Entails.rfl))
        sep_cancel)
      ?_
    dsimp only [gprPost, unifiedDoReserveFreshSpec, regsOfGpr]
    rw [show (0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat = 1 from rfl,
        hcap8, Nat.one_mul, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun ptr1 => ?_
    refine entails_pure_left_pair fun ⟨hp1_ne, _, _, hp1_bnd⟩ => ?_
    refine Entails.trans ?_ (hB7_after 8 ptr1 1#64 rfl (by decide) (by decide) (by decide) hp1_ne hp1_bnd)
    rw [hst12_0p, hst12_0s, show BitVec.ofNat 64 0 = 0#64 from rfl]
    simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
    sep_cancel
  · have hnm_ne : BitVec.ofNat 64 nameBytes.length ≠ 0#64 := ofNat64_ne_zero hnm0 (by omega)
    have hacap_ne : addrCap ≠ 0 := by omega
    simp only [hacap_ne, ↓reduceIte]
    prog_branch_true
    prog_enter; prog_steps_block
    refine wpMidOps_call_ext_gpr0 (xs := [])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
        ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        ptsTo addrBufPtr dqAddr nameBytes ∗
        (if dqAddr = .full then
           ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
           A.Block addrBufPtr addrCap
         else emp) ∗
        ptsToU8 (addrPtr + 24#64) dqAddr devId ∗ A.Heap physAvail slotsAvail)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl (by dsimp only [gprPre, rustNoAllocShimSpec]; sep_cancel) ?_
    prog_steps_block
    have hst12_p : addrTextStep12Phys A nameBytes.length =
        A.allocPhys nameBytes.length + A.reallocPhys (Nat.max 8 (2 * nameBytes.length)) := by
      dsimp only [addrTextStep12Phys]; rw [ite_eq_right (fun h => absurd h hnm0)]
    have hst12_s : addrTextStep12Slots A nameBytes.length =
        A.allocSlots nameBytes.length + A.reallocSlots (Nat.max 8 (2 * nameBytes.length)) := by
      dsimp only [addrTextStep12Slots]; rw [ite_eq_right (fun h => absurd h hnm0)]
    have hst12_le_p : addrTextStep12Phys A nameBytes.length ≤ physAvail := by
      dsimp only [addrTextTotalPhys] at hphys; omega
    have hst12_le_s : addrTextStep12Slots A nameBytes.length ≤ slotsAvail := by
      dsimp only [addrTextTotalSlots] at hslots; omega
    refine wpMidOps_call_ext_gpr1
      (xs := [BitVec.ofNat 64 nameBytes.length, 1#64])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
        ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        ptsTo addrBufPtr dqAddr nameBytes ∗
        (if dqAddr = .full then
           ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
           A.Block addrBufPtr addrCap
         else emp) ∗
        ptsToU8 (addrPtr + 24#64) dqAddr devId)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inl ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩)) rfl rfl
      (by
        dsimp only [gprPre, unifiedRdlAllocSpec, regsOfGpr]
        rw [hnm_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro ptr0
    dsimp only [gprPost, unifiedRdlAllocSpec, regsOfGpr]
    rw [hnm_nat]
    refine entails_pure_left_pair fun ⟨hp0_ne, _, _, hp0_bnd⟩ => ?_
    prog_steps_block; prog_branch_false
    prog_enter; prog_steps_block
    refine wpMidOps_call_ext_gpr1
      (xs := [ptr0, addrBufPtr, BitVec.ofNat 64 nameBytes.length])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
        ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        (if dqAddr = .full then
           ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
           A.Block addrBufPtr addrCap
         else emp) ∗
        ptsToU8 (addrPtr + 24#64) dqAddr devId ∗
        A.Block ptr0 nameBytes.length ∗
        A.Heap (physAvail - A.allocPhys nameBytes.length) (slotsAvail - A.allocSlots nameBytes.length))
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqAddr, nameBytes, rfl⟩))) rfl rfl
      (by
        dsimp only [gprPre, memcpyUninitSpec, regsOfGpr]
        rw [hnm_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hp0_bnd, by omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro _r0
    dsimp only [gprPost, memcpyUninitSpec, regsOfGpr]
    prog_steps_block
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have hc1_eq : rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) = Nat.max 8 (2 * nameBytes.length) :=
      rawVecGrowCapGen_u8_pos (by omega)
    have hc1_eq_bv : 1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) =
        Nat.max 8 (2 * nameBytes.length) := by
      rw [Nat.one_mul, hnm_nat, h1_nat, hc1_eq]
    have ⟨hc1_8, hc1_req, _, _, _⟩ :=
      grow_u8_bounds (oldCap := nameBytes.length) (by omega)
        (reqCap := (BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)
        (by rw [hnm_nat]; change nameBytes.length + 1 ≤ 16384; omega)
    have hc1_le16 : rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) ≤ 16384 := by
      rw [hc1_eq]; change max _ _ ≤ _; omega
    have href_repack :
        (ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
          ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
          ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo addrBufPtr dqAddr nameBytes ∗
          (if dqAddr = .full then
             ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
             A.Block addrBufPtr addrCap
           else emp) ∗
          ptsToU8 (addrPtr + 24#64) dqAddr devId) ⊢
        CliAddressRef A.Block addrPtr dqAddr nameBytes devId := by
      dsimp only [CliAddressRef, RustVecU8Own]
      refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ addrCap)
      refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
      simp only [hacap_ne, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
    refine wpMidOps_call_ext_gpr0
      (xs := [ab 0, BitVec.ofNat 64 nameBytes.length, 1#64, 1#64, 1#64])
      (F := ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
        ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24 ∗
        CliAddressRef A.Block addrPtr dqAddr nameBytes devId)
      (fun _ _ => by dsimp only [chProg]; rw [ite_eq_right (by decide)]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨ab 0, ptr0, nameBytes.length, nameBytes,
        physAvail - A.allocPhys nameBytes.length, slotsAvail - A.allocSlots nameBytes.length, rfl⟩⟩))))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedDoReserveGrowSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ptsToU64]
        rw [show A.Block ptr0 nameBytes.length = A.Block ptr0 (1 * nameBytes.length) by rw [Nat.one_mul],
            Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
        refine Entails.trans (Q :=
          (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 ptr0) ∗
            ptsTo ptr0 .full nameBytes ∗ A.Block ptr0 nameBytes.length ∗
            A.Heap (physAvail - A.allocPhys nameBytes.length) (slotsAvail - A.allocSlots nameBytes.length)) ∗
          (ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
            ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToUninit sretPtr 24) ∗
          (ptsToU64 addrPtr dqAddr (BitVec.ofNat 64 addrCap) ∗
            ptsToU64 (addrPtr + 8#64) dqAddr addrBufPtr ∗
            ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
            ptsTo addrBufPtr dqAddr nameBytes ∗
            (if dqAddr = .full then
               ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
               A.Block addrBufPtr addrCap
             else emp) ∗
            ptsToU8 (addrPtr + 24#64) dqAddr devId))
          (by dsimp only [ptsToU64]; sep_cancel) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ href_repack)) ?_
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, hab0_16, rfl, rfl, by decide, by decide, by decide, by omega, hp0_ne, by omega,
           by rw [hc1_eq_bv]; change max _ _ ≤ _; omega, by rw [hc1_eq_bv]; omega, by rw [hc1_eq_bv]; omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    dsimp only [gprPost, unifiedDoReserveGrowSpec, regsOfGpr]
    rw [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun ptr1 => ?_
    refine entails_pure_left_pair fun ⟨hp1_ne, _, _, hp1_bnd⟩ => ?_
    have hhm := A.Heap_mono
      (pa' := physAvail - addrTextStep12Phys A nameBytes.length)
      (sa' := slotsAvail - addrTextStep12Slots A nameBytes.length)
      (pa := physAvail - A.allocPhys nameBytes.length -
        A.reallocPhys (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) +
        A.freeRefund (1 * nameBytes.length))
      (sa := slotsAvail - A.allocSlots nameBytes.length -
        A.reallocSlots (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)))
      (by rw [hc1_eq_bv]; omega) (by rw [hc1_eq_bv]; omega)
    simp only [Nat.one_mul, hnm_nat, h1_nat] at hhm hp1_bnd hc1_req hc1_8 ⊢
    refine Entails.trans ?_ (hB7_after (rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1)) ptr1
      ptr0 hc1_eq hc1_req hc1_8 hc1_le16 hp1_ne hp1_bnd)
    sep_rw [hhm]
    sep_cancel

theorem stores_address_text_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  let A := mkMallocngCliAlloc m hpl_rt hrt hm
  by_cases h8180 : nameBytes.length ≤ 8180
  · have hp_le : addrTextTotalPhys A nameBytes.length ≤ ADDR_TEXT_PHYS := by
      have hap : ADDR_TEXT_PHYS = 4 * IO_STEP_PHYS := rfl
      have hfc : 65536 ≤ FILE_CAP := by dsimp [FILE_CAP]; decide
      have hm1 : Nat.max 8 (2 * nameBytes.length) ≤ 16384 := by change max _ _ ≤ _; omega
      dsimp only [addrTextTotalPhys, addrTextStep12Phys, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocPhysCost_le_io_step (req := 8) (by omega)
      have hn := mallocPhysCost_le_io_step (req := nameBytes.length) (by omega)
      have hc1 := reallocPhysCost_le_io_step (req := Nat.max 8 (2 * nameBytes.length)) (by omega)
      split_ifs <;> omega
    have hs_le : addrTextTotalSlots A nameBytes.length ≤ ADDR_TEXT_SLOTS := by
      have has : ADDR_TEXT_SLOTS = 5 * IO_STEP_SLOTS := rfl
      dsimp only [addrTextTotalSlots, addrTextStep12Slots, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocSlotsCost_le_io_step 8
      have hn := mallocSlotsCost_le_io_step nameBytes.length
      have hc1 := reallocSlotsCost_le_io_step (Nat.max 8 (2 * nameBytes.length))
      split_ifs <;> omega
    refine AbiCallOk.conseq
      (spec := unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail)
      (by dsimp only [unifiedAddressTextSpec, addressTextSpec, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
          change 1088 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
            1088 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
          omega)
      (fun _ => by
        dsimp only [addressTextSpec, unifiedAddressTextSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [addressTextSpec, unifiedAddressTextSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (A.Heap_mono (by omega) (by omega))))
      (stores_address_text_code_gen_ok A (by dsimp [A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
        sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
        hpl_rt hno_ven hsym_mc hcode hdec hdr hfg hmc_ctx hrt)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [addressTextSpec]
    exact reaches_pull_pure_4 fun h => (h8180 h.2.2.2.1).elim

theorem stores_address_text_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_code_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem stores_address_text_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  exact stores_address_text_code_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmtAddrText
