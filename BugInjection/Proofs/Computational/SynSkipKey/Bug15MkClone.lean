/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import ProofLib.Arm64.VDec.IR.Tactics
import ProofLib.Arm64.VDec.IR.Ergonomics
import ProofLib.Arm64.VDec.Lift.FnSound
import ProofLib.Arm64.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Runtime.AllocShims
import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneDecomp

/-!
# `Bug15` `MessageKey::clone` Seed-Path Contract (`SynSkipKey.Bug15MkClone`)

Proves `bug15_mk_clone_seed_ok` for `Synthetic/Bug15`'s `chain::MessageKey::clone` atom on
`Seed`-form message keys (`cipherKey = []`, `macKey = []`, `iv = []`, `1 ≤ seed.length ≤ MAX_MALLOC_REQ`),
certified via the pruned 7-block `Bug15MkCloneDecomp` (`decide +kernel`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_mono sepConj_mono sepConj_mono_left sepConj_mono_right
  emp_sepConj sepConj_emp sepConj_assoc pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
)
open VDec.IR (IRReaches CalleeEnv)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneDecomp (
  bug15MkCloneMachCFG bug15MkCloneHints bug15MkCloneIR
  bug15MkClone_decompiled bug15MkClone_all64
  bug15MkClone_ir_0 bug15MkClone_ir_4 bug15MkClone_ir_5
  bug15MkClone_ir_6 bug15MkClone_ir_7 bug15MkClone_ir_8 bug15MkClone_ir_10
)

abbrev bug15MkCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

private def mkAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

#derive_abi_frames mkAllocSpec

private theorem mk_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (mkAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [mkAllocSpec]
  refine AtomSep.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine AtomSep.Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hrtPl hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post (fun _ => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

/-- Stack budget for `bug15MkClone` (`112` B frame + `max(mallocStackNeed, 64)`). -/
@[expose] def bug15MkCloneStackNeed (mallocStackNeed : Nat) : Nat :=
  112 + max mallocStackNeed 64

/-- Exact `Seed`-form `MessageKey` ownership produced by `MessageKey::clone`:
`cipherKey`, `macKey`, and `iv` have `cap = 0` (no heap allocation to dealloc), and `seed`
has exact `cap = len` backed by `buf`. -/
@[expose] def ProtoMessageKeySeedExactOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) : SepProp :=
  ∃ₛ buf : BitVec 64, ∃ₛ pad4 : List (BitVec 8),
    ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ mk.seed.length < 2 ^ 63 ∧
      buf ≠ 0#64 ∧ buf.toNat + mk.seed.length ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
    ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64 ∗
    ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗ ptsToU64 (ptr + 40#64) .full 0#64 ∗
    ptsToU64 (ptr + 48#64) .full 0#64 ∗ ptsToU64 (ptr + 56#64) .full 1#64 ∗ ptsToU64 (ptr + 64#64) .full 0#64 ∗
    ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
    ptsToU64 (ptr + 80#64) .full buf ∗
    ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
    ptsTo buf .full mk.seed ∗ block buf mk.seed.length ∗
    ptsToU32 (ptr + 96#64) .full mk.index ∗
    ptsTo (ptr + 100#64) .full pad4

/-- AAPCS64 contract for `MessageKey::clone(dst @ x0, src @ x1)` on a `Seed`-form key. -/
@[expose] def bug15MkCloneSeedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = srcPtr ∧
      dstPtr.toNat + 104 ≤ 2 ^ 64 ∧
      mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧
      1 ≤ mk.seed.length ∧ mk.seed.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost mk.seed.length ≤ physAvail ∧ mallocSlotsCost mk.seed.length ≤ slotsAvail⌝ ∗
    ptsToUninit dstPtr 104 ∗
    ProtoMessageKeyOwn block srcPtr dq mk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoMessageKeySeedExactOwn block dstPtr mk ∗
    ProtoMessageKeyOwn block srcPtr dq mk ∗
    heap (physAvail - mallocPhysCost mk.seed.length) (slotsAvail - mallocSlotsCost mk.seed.length)

#derive_abi_frames bug15MkCloneSeedSpec

private def mkCloneCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug15MkCloneMachCFG.symSigs [
    fun s => ∃ req align pa sa, s = abiCallSpec 2 1 (mkAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)
  ]

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- `Bug15` `MessageKey::clone` satisfies `bug15MkCloneSeedSpec` (`0-sorry`). -/
theorem bug15_mk_clone_seed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hmc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr bug15MkCloneAtom.id) ctx
      (bug15MkCloneSeedSpec m.Heap m.Block dstPtr srcPtr dq mk physAvail slotsAvail
        (bug15MkCloneStackNeed m.mallocStackNeed)) := by
  let mcs := max m.mallocStackNeed 64
  have hcallees : VDec.Lift.CalleeAbiEnv onExit bug15MkCloneAtom pl ctx mcs
      bug15MkCloneMachCFG.symSigs (mkCloneCallees m) bug15MkCloneMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 =>
      cases h
      exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ ⟨req, align, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [mkAllocSpec, mcs]; omega, mk_alloc_ok m req align pa sa hrtPl hrt hm⟩
    | 1 =>
      cases h
      exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ hs =>
        ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec, mcs]; omega,
          rust_no_alloc_shim_in_runtime_ctx hrtPl hrt⟩
    | 2 =>
      cases h
      exact calleeEntryOk_abi rfl (fun r _ _ _ => hno_ven r.offset) fun _ ⟨dq0, bs0, hs⟩ =>
        ⟨_, hs, {}, by dsimp [memcpyUninitSpec, mcs]; omega,
          AbiCallOk.mono_ctx hmc (memcpy_uninit_sym_ok dq0 bs0 hsym_mc)⟩
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug15MkCloneAtom bug15MkCloneMachCFG bug15MkCloneHints bug15MkCloneIR (mkCloneCallees m)
    (bug15MkCloneSeedSpec m.Heap m.Block dstPtr srcPtr dq mk physAvail slotsAvail
      (bug15MkCloneStackNeed m.mallocStackNeed))
    2 0 mcs hcode bug15MkClone_decompiled bug15MkClone_all64 rfl rfl rfl
    rfl
    {} hcallees (VDec.Lift.irFnOkWith_abi2 fun ab v0 v1 _ => ?_)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
  dsimp only [bug15MkCloneSeedSpec, bug15MkCloneIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hdst104, hck0, hmk0, hiv0, hseed1, hseedMax, hpa, hsa⟩
  subst v0; subst v1
  -- Unpack src ProtoMessageKeyOwn
  have hunf_src : ProtoMessageKeyOwn m.Block srcPtr dq mk =
      (∃ₛ pad : List (BitVec 8),
        ⌜srcPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own m.Block srcPtr dq mk.cipherKey ∗
        RustVecU8Own m.Block (srcPtr + 24#64) dq mk.macKey ∗
        RustVecU8Own m.Block (srcPtr + 48#64) dq mk.iv ∗
        RustVecU8Own m.Block (srcPtr + 72#64) dq mk.seed ∗
        ptsToU32 (srcPtr + 96#64) dq mk.index ∗
        ptsTo (srcPtr + 100#64) dq pad) := rfl
  ir_sep_rw [hunf_src]
  ir_exists srcPad; ir_pure_left ⟨hsrc104, hsrcPad⟩
  -- Unpack the 4 Vec headers in src
  have hunf_vec (p : BitVec 64) (bs : List (BitVec 8)) :
      RustVecU8Own m.Block p dq bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              m.Block bufPtr cap
            else emp))) := rfl
  ir_sep_rw [hunf_vec srcPtr mk.cipherKey]
  ir_exists cCap; ir_exists cBuf; ir_pure_left ⟨hc24, hcLe, hc63, hcNz, hcBnd⟩
  ir_sep_rw [hunf_vec (srcPtr + 24#64) mk.macKey]
  ir_exists mCap; ir_exists mBuf; ir_pure_left ⟨hm24, hmLe, hm63, hmNz, hmBnd⟩
  ir_sep_rw [hunf_vec (srcPtr + 48#64) mk.iv]
  ir_exists iCap; ir_exists iBuf; ir_pure_left ⟨hi24, hiLe, hi63, hiNz, hiBnd⟩
  ir_sep_rw [hunf_vec (srcPtr + 72#64) mk.seed]
  ir_exists sCap; ir_exists sBuf; ir_pure_left ⟨hs24, hsLe, hs63, hsNz, hsBnd⟩
  have hsCap_nz : sCap ≠ 0 := by omega
  simp only [hsCap_nz, ↓reduceIte, hck0, hmk0, hiv0, List.length_nil]
  -- Pack src back after reading
  have hpack_src :
      (ptsToU64 srcPtr dq (BitVec.ofNat 64 cCap) ∗ ptsToU64 (srcPtr + (8 : BitVec 64)) dq cBuf ∗
        ptsToU64 (srcPtr + (16 : BitVec 64)) dq 0#64 ∗
        (if cCap = 0 then emp else ptsTo cBuf dq [] ∗
          (if dq = .full then ptsToUninit (cBuf + 0#64) (cCap - 0) ∗ m.Block cBuf cCap else emp)) ∗
        ptsToU64 (srcPtr + (24 : BitVec 64)) dq (BitVec.ofNat 64 mCap) ∗
        ptsToU64 (srcPtr + (24 : BitVec 64) + (8 : BitVec 64)) dq mBuf ∗
        ptsToU64 (srcPtr + (24 : BitVec 64) + (16 : BitVec 64)) dq 0#64 ∗
        (if mCap = 0 then emp else ptsTo mBuf dq [] ∗
          (if dq = .full then ptsToUninit (mBuf + 0#64) (mCap - 0) ∗ m.Block mBuf mCap else emp)) ∗
        ptsToU64 (srcPtr + (48 : BitVec 64)) dq (BitVec.ofNat 64 iCap) ∗
        ptsToU64 (srcPtr + (48 : BitVec 64) + (8 : BitVec 64)) dq iBuf ∗
        ptsToU64 (srcPtr + (48 : BitVec 64) + (16 : BitVec 64)) dq 0#64 ∗
        (if iCap = 0 then emp else ptsTo iBuf dq [] ∗
          (if dq = .full then ptsToUninit (iBuf + 0#64) (iCap - 0) ∗ m.Block iBuf iCap else emp)) ∗
        ptsToU64 (srcPtr + (72 : BitVec 64)) dq (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (srcPtr + (72 : BitVec 64) + (8 : BitVec 64)) dq sBuf ∗
        ptsToU64 (srcPtr + (72 : BitVec 64) + (16 : BitVec 64)) dq (BitVec.ofNat 64 mk.seed.length) ∗
        ptsTo sBuf dq mk.seed ∗
        (if dq = .full then ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length) (sCap - mk.seed.length) ∗ m.Block sBuf sCap else emp) ∗
        ptsToU32 (srcPtr + (96 : BitVec 64)) dq mk.index ∗
        ptsTo (srcPtr + (100 : BitVec 64)) dq srcPad) ⊢
      ProtoMessageKeyOwn m.Block srcPtr dq mk := by
    rw [hunf_src]
    refine Entails.trans ?_ (sepExists_intro _ srcPad)
    refine pure_sepConj_intro_left ⟨hsrc104, hsrcPad⟩ ?_
    have hp_c :
        (ptsToU64 srcPtr dq (BitVec.ofNat 64 cCap) ∗ ptsToU64 (srcPtr + (8 : BitVec 64)) dq cBuf ∗
          ptsToU64 (srcPtr + (16 : BitVec 64)) dq 0#64 ∗
          (if cCap = 0 then emp else ptsTo cBuf dq [] ∗
            (if dq = .full then ptsToUninit (cBuf + 0#64) (cCap - 0) ∗ m.Block cBuf cCap else emp))) ⊢
        RustVecU8Own m.Block srcPtr dq mk.cipherKey := by
      rw [hck0]; dsimp only [RustVecU8Own, List.length_nil]
      refine Entails.trans ?_ (sepExists_intro _ cCap)
      refine Entails.trans ?_ (sepExists_intro _ cBuf)
      refine pure_sepConj_intro_left ⟨hc24, Nat.zero_le _, hc63, hcNz, hcBnd⟩ Entails.rfl
    have hp_m :
        (ptsToU64 (srcPtr + (24 : BitVec 64)) dq (BitVec.ofNat 64 mCap) ∗
          ptsToU64 (srcPtr + (24 : BitVec 64) + (8 : BitVec 64)) dq mBuf ∗
          ptsToU64 (srcPtr + (24 : BitVec 64) + (16 : BitVec 64)) dq 0#64 ∗
          (if mCap = 0 then emp else ptsTo mBuf dq [] ∗
            (if dq = .full then ptsToUninit (mBuf + 0#64) (mCap - 0) ∗ m.Block mBuf mCap else emp))) ⊢
        RustVecU8Own m.Block (srcPtr + 24#64) dq mk.macKey := by
      rw [hmk0]; dsimp only [RustVecU8Own, List.length_nil]
      refine Entails.trans ?_ (sepExists_intro _ mCap)
      refine Entails.trans ?_ (sepExists_intro _ mBuf)
      refine pure_sepConj_intro_left ⟨hm24, Nat.zero_le _, hm63, hmNz, hmBnd⟩ Entails.rfl
    have hp_i :
        (ptsToU64 (srcPtr + (48 : BitVec 64)) dq (BitVec.ofNat 64 iCap) ∗
          ptsToU64 (srcPtr + (48 : BitVec 64) + (8 : BitVec 64)) dq iBuf ∗
          ptsToU64 (srcPtr + (48 : BitVec 64) + (16 : BitVec 64)) dq 0#64 ∗
          (if iCap = 0 then emp else ptsTo iBuf dq [] ∗
            (if dq = .full then ptsToUninit (iBuf + 0#64) (iCap - 0) ∗ m.Block iBuf iCap else emp))) ⊢
        RustVecU8Own m.Block (srcPtr + 48#64) dq mk.iv := by
      rw [hiv0]; dsimp only [RustVecU8Own, List.length_nil]
      refine Entails.trans ?_ (sepExists_intro _ iCap)
      refine Entails.trans ?_ (sepExists_intro _ iBuf)
      refine pure_sepConj_intro_left ⟨hi24, Nat.zero_le _, hi63, hiNz, hiBnd⟩ Entails.rfl
    have hp_s :
        (ptsToU64 (srcPtr + (72 : BitVec 64)) dq (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (srcPtr + (72 : BitVec 64) + (8 : BitVec 64)) dq sBuf ∗
          ptsToU64 (srcPtr + (72 : BitVec 64) + (16 : BitVec 64)) dq (BitVec.ofNat 64 mk.seed.length) ∗
          ptsTo sBuf dq mk.seed ∗
          (if dq = .full then ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length) (sCap - mk.seed.length) ∗ m.Block sBuf sCap else emp)) ⊢
        RustVecU8Own m.Block (srcPtr + 72#64) dq mk.seed := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ sCap)
      refine Entails.trans ?_ (sepExists_intro _ sBuf)
      simp only [hsCap_nz, ↓reduceIte]
      refine pure_sepConj_intro_left ⟨hs24, hsLe, hs63, hsNz, hsBnd⟩ Entails.rfl
    refine Entails.trans ?_ (sepConj_mono hp_c (sepConj_mono hp_m (sepConj_mono hp_i (sepConj_mono hp_s Entails.rfl))))
    sep_perm
  -- Normalize src pointer arithmetic
  have ha10 : srcPtr + (16 : BitVec 64) = srcPtr + 0x10#64 := by bv_omega
  have ha28 : srcPtr + (24 : BitVec 64) + (16 : BitVec 64) = srcPtr + 0x28#64 := by bv_omega
  have ha40 : srcPtr + (48 : BitVec 64) + (16 : BitVec 64) = srcPtr + 0x40#64 := by bv_omega
  have ha50 : srcPtr + (72 : BitVec 64) + (8 : BitVec 64) = srcPtr + 0x50#64 := by bv_omega
  have ha58 : srcPtr + (72 : BitVec 64) + (16 : BitVec 64) = srcPtr + 0x58#64 := by bv_omega
  have ha60 : srcPtr + (96 : BitVec 64) = srcPtr + 0x60#64 := by bv_omega
  rw [ha10, ha28, ha40, ha50, ha58, ha60]
  -- Block 0: load cipherKey.len (=0) & index -> branch eqZero64 to B6
  ir_blk bug15MkClone_ir_0
  ir_branch hbr0; swap; · exfalso; revert hbr0; decide
  -- Block 6: load macKey.len (=0) -> branch neZero64 false -> B7
  ir_blk bug15MkClone_ir_6
  ir_branch hbr6; · exfalso; revert hbr6; decide
  -- Block 7: load iv.len (=0) -> branch neZero64 false -> B8
  ir_blk bug15MkClone_ir_7
  ir_branch hbr7; · exfalso; revert hbr7; decide
  -- Block 8: load seed.len (>0) -> branch neZero64 true -> B4
  ir_blk bug15MkClone_ir_8
  have hseed_ne0 : BitVec.ofNat 64 mk.seed.length ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    have hlt : mk.seed.length < 2 ^ 64 := Nat.lt_of_le_of_lt hseedMax (by decide)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    omega
  ir_branch hbr8; swap; · exfalso; exact hseed_ne0 (by simpa using hbr8)
  -- Block 4: load seed.bufPtr, call no_alloc_shim, call alloc(seed.len, 1) -> B5
  ir_blk bug15MkClone_ir_4
  ir_call (rustNoAllocShimSpec)
  · ir_steps
    ir_call (mkAllocSpec m.Heap m.Block mk.seed.length 1 physAvail slotsAvail m.mallocStackNeed) with newBuf
    · ir_pure_left ⟨hnb_nz, _, hnb_bnd⟩
      ir_steps
      ir_branch hbr4; · exfalso; exact hnb_nz (by simpa using hbr4)
      -- Block 5: call memcpy(newBuf, sBuf, seed.len) -> B10
      ir_blk bug15MkClone_ir_5
      have hseed_tn : (BitVec.ofNat 64 mk.seed.length).toNat = mk.seed.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hseedMax (by decide))]
      ir_sep_rw [show ptsToUninit newBuf mk.seed.length =
        ptsToUninit newBuf (BitVec.ofNat 64 mk.seed.length).toNat by rw [hseed_tn]]
      ir_call (memcpyUninitSpec dq mk.seed) with _mc
      · ir_pure_left _
        ir_steps
        -- Split dstPtr 104 bytes into 6 x 16 + 4 + 4
        have hdst_sp : ptsToUninit dstPtr 104 =
            (ptsToUninit dstPtr 8 ∗ ptsToUninit (dstPtr + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x10#64) 8 ∗ ptsToUninit (dstPtr + 0x10#64 + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x20#64) 8 ∗ ptsToUninit (dstPtr + 0x20#64 + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x30#64) 8 ∗ ptsToUninit (dstPtr + 0x30#64 + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x40#64) 8 ∗ ptsToUninit (dstPtr + 0x40#64 + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x50#64) 8 ∗ ptsToUninit (dstPtr + 0x50#64 + 8#64) 8 ∗
             ptsToUninit (dstPtr + 0x60#64) 4 ∗ ptsToUninit (dstPtr + 100#64) 4) := by
          have s1 := ptsToUninit_add (addr := dstPtr) (m := 100) (n := 4) (by decide)
          have s2 := ptsToUninit_add (addr := dstPtr) (m := 96) (n := 4) (by decide)
          have s3 := ptsToUninit_add (addr := dstPtr) (m := 88) (n := 8) (by decide)
          have s4 := ptsToUninit_add (addr := dstPtr) (m := 80) (n := 8) (by decide)
          have s5 := ptsToUninit_add (addr := dstPtr) (m := 72) (n := 8) (by decide)
          have s6 := ptsToUninit_add (addr := dstPtr) (m := 64) (n := 8) (by decide)
          have s7 := ptsToUninit_add (addr := dstPtr) (m := 56) (n := 8) (by decide)
          have s8 := ptsToUninit_add (addr := dstPtr) (m := 48) (n := 8) (by decide)
          have s9 := ptsToUninit_add (addr := dstPtr) (m := 40) (n := 8) (by decide)
          have s10 := ptsToUninit_add (addr := dstPtr) (m := 32) (n := 8) (by decide)
          have s11 := ptsToUninit_add (addr := dstPtr) (m := 24) (n := 8) (by decide)
          have s12 := ptsToUninit_add (addr := dstPtr) (m := 16) (n := 8) (by decide)
          have s13 := ptsToUninit_add (addr := dstPtr) (m := 8) (n := 8) (by decide)
          conv_lhs =>
            rw [show ptsToUninit dstPtr 104 = ptsToUninit dstPtr (100 + 4) from rfl, s1,
                show ptsToUninit dstPtr 100 = ptsToUninit dstPtr (96 + 4) from rfl, s2,
                show ptsToUninit dstPtr 96 = ptsToUninit dstPtr (88 + 8) from rfl, s3,
                show ptsToUninit dstPtr 88 = ptsToUninit dstPtr (80 + 8) from rfl, s4,
                show ptsToUninit dstPtr 80 = ptsToUninit dstPtr (72 + 8) from rfl, s5,
                show ptsToUninit dstPtr 72 = ptsToUninit dstPtr (64 + 8) from rfl, s6,
                show ptsToUninit dstPtr 64 = ptsToUninit dstPtr (56 + 8) from rfl, s7,
                show ptsToUninit dstPtr 56 = ptsToUninit dstPtr (48 + 8) from rfl, s8,
                show ptsToUninit dstPtr 48 = ptsToUninit dstPtr (40 + 8) from rfl, s9,
                show ptsToUninit dstPtr 40 = ptsToUninit dstPtr (32 + 8) from rfl, s10,
                show ptsToUninit dstPtr 32 = ptsToUninit dstPtr (24 + 8) from rfl, s11,
                show ptsToUninit dstPtr 24 = ptsToUninit dstPtr (16 + 8) from rfl, s12,
                show ptsToUninit dstPtr 16 = ptsToUninit dstPtr (8 + 8) from rfl, s13]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
        ir_sep_rw [hdst_sp]
        -- Materialize dst pad4 before returning
        ir_materialize_uninit (dstPtr + 100#64), dstPad, hdstPad
        -- Block 10: store all 100 bytes and return
        ir_blk bug15MkClone_ir_10
        -- Repack src and dst ProtoMessageKeyOwn at return entailment
        have hidx_eq :
            BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 mk.index))))) =
            mk.index := by
          bv_omega
        have h1_64 : BitVec.zeroExtend 64 1#32 = (1 : BitVec 64) := by decide
        have hdst_pack :
            (ptsToU64 dstPtr .full 0#64 ∗ ptsToU64 (dstPtr + (8 : BitVec 64)) .full 1#64 ∗
              ptsToU64 (dstPtr + (16 : BitVec 64)) .full 0#64 ∗
              ptsToU64 (dstPtr + (16 : BitVec 64) + (8 : BitVec 64)) .full 0#64 ∗
              ptsToU64 (dstPtr + (32 : BitVec 64)) .full 1#64 ∗
              ptsToU64 (dstPtr + (32 : BitVec 64) + (8 : BitVec 64)) .full 0#64 ∗
              ptsToU64 (dstPtr + (48 : BitVec 64)) .full 0#64 ∗
              ptsToU64 (dstPtr + (48 : BitVec 64) + (8 : BitVec 64)) .full 1#64 ∗
              ptsToU64 (dstPtr + (64 : BitVec 64)) .full 0#64 ∗
              ptsToU64 (dstPtr + (64 : BitVec 64) + (8 : BitVec 64)) .full (BitVec.ofNat 64 mk.seed.length) ∗
              ptsToU64 (dstPtr + (80 : BitVec 64)) .full newBuf ∗
              ptsToU64 (dstPtr + (80 : BitVec 64) + (8 : BitVec 64)) .full (BitVec.ofNat 64 mk.seed.length) ∗
              ptsTo newBuf .full mk.seed ∗ m.Block newBuf mk.seed.length ∗
              ptsToU32 (dstPtr + (96 : BitVec 64)) .full mk.index ∗
              ptsTo (dstPtr + (100 : BitVec 64)) .full dstPad) ⊢
            ProtoMessageKeySeedExactOwn m.Block dstPtr mk := by
          dsimp only [ProtoMessageKeySeedExactOwn]
          refine Entails.trans ?_ (sepExists_intro _ newBuf)
          refine Entails.trans ?_ (sepExists_intro _ dstPad)
          refine pure_sepConj_intro_left
            ⟨hdst104, Nat.lt_of_le_of_lt hseedMax (by decide), hnb_nz, hnb_bnd, hdstPad⟩ ?_
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_perm
        rw [hidx_eq, h1_64]
        dsimp only [VDec.Lift.abiCallPost, bug15MkCloneSeedSpec]
        rw [sepConj_emp]
        refine Entails.trans ?_ (sepConj_mono hdst_pack (sepConj_mono hpack_src Entails.rfl))
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
    · -- alloc pre
      exact ⟨rfl, rfl, hseed1, hseedMax, by decide, by omega, hpa, hsa⟩

end BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone
