/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.CliSpqrRatchetFinishGrowDecomp
import GeneratedLean.VDec.CliSpqrRatchetDoReserveDecomp

/-! # `libsignal_cli_ratchet` `RawVecInner` (`Cli.SpqrSendRawVec`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendRawVec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro pure_sepConj_intro_left ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_c
)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open VDec.Lift (FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_double)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  ratchetFinishGrowAtom ratchetDoReserveAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open GeneratedLean.VDec.CliSpqrRatchetFinishGrowDecomp (
  cliSpqrRatchetFinishGrowMachCFG cliSpqrRatchetFinishGrowHints
  cliSpqrRatchetFinishGrowIR cliSpqrRatchetFinishGrow_decompiled
)
open GeneratedLean.VDec.CliSpqrRatchetDoReserveDecomp (
  cliSpqrRatchetDoReserveMachCFG cliSpqrRatchetDoReserveHints
  cliSpqrRatchetDoReserveIR cliSpqrRatchetDoReserve_decompiled
)

/-! ## 1. Explicit-Capacity `Vec<u8>` Ownership & Reserve Budget Models -/

/-- Rust `Vec<u8>` / `String` (`24` B header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`) with
explicit capacity `cap`, `rfl`-refining `RustVecU8Own`. -/
@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp))

theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs := rfl

theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap

theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp}
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ⊢
      RustVecU8CapOwn block ptr .full cap bs := by
  iStart as [h0 [h1 [h2 htail]]]
  dsimp only [RustVecU8CapOwn]
  iExists bufPtr; simp only [↓reduceIte]; iFrame!

/-- Combined allocator sub-stack budget covering both fresh `malloc` and `realloc`. -/
@[expose] def ratchetRawVecSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat := Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)
@[expose] def ratchetGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if oldCap = 0 then physAvail - mallocPhysCost newCap else physAvail - reallocPhysCost newCap + freePhysRefund oldCap
@[expose] def ratchetGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if oldCap = 0 then slotsAvail - mallocSlotsCost newCap else slotsAvail - reallocSlotsCost newCap
@[expose] def RatchetGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  1 ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
    (if oldCap = 0 then mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail
     else reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail)

/-- Unified `Vec<u8>`-header `AbiSpec` for `ratchetDoReserveAtom` (`oldCap = 0` or `1 ≤ oldCap`). -/
@[expose] def ratchetDoReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + subStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ RatchetGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    RustVecU8CapOwn block selfPtr .full oldCap bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    RustVecU8CapOwn block selfPtr .full newCap bs ∗
    heap (ratchetGrowPhysAfter oldCap newCap physAvail) (ratchetGrowSlotsAfter oldCap newCap slotsAvail)

#derive_abi_frames ratchetDoReserveSpec

private def ratchetDoReserveCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := 96 + subStackNeed)
    (pre := fun x0 x1 x2 =>
      let newCap := rawVecGrowCap oldCap (x1.toNat + x2.toNat)
      ⌜x0 = selfPtr ∧ RatchetGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
      RustVecU8CapOwn block selfPtr .full oldCap bs ∗ heap physAvail slotsAvail)
    (post := fun _ x1 x2 _ =>
      let newCap := rawVecGrowCap oldCap (x1.toNat + x2.toNat)
      RustVecU8CapOwn block selfPtr .full newCap bs ∗
      heap (ratchetGrowPhysAfter oldCap newCap physAvail) (ratchetGrowSlotsAfter oldCap newCap slotsAvail))

/-! ## 2. `<RawVecInner>::finish_grow` & `do_reserve_and_handle` via `ProofLib.VDec.V2` -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega

private theorem bv_max_csel_hi {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true
     then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (Nat.max a b) := by
  rw [AtomSep.conditionHolds_HI_subPState]
  have hlt : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) ↔ b < a := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  by_cases h : b < a
  · rw [decide_eq_true (hlt.mpr h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)
  · rw [decide_eq_false (mt hlt.mp h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem rawVecGrowCap_csel_hi {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let m1 := if Arm64.ConditionHolds Arm64.CondCode.HI
        (AtomSep.subPState sum (BitVec.ofNat 64 oldCap <<< 1)) = true
      then sum else BitVec.ofNat 64 oldCap <<< 1
    (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState m1 8#64) = true
     then m1 else BitVec.zeroExtend 64 8#32) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl_le := rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hsum : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat, Nat.mod_eq_of_lt (by omega)]
  have hshl : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), show oldCap * 2 ^ 1 = 2 * oldCap by omega,
      Nat.mod_eq_of_lt (by omega : 2 * oldCap < 2 ^ 64)]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    have : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) := Nat.le_max_left _ 8
    omega
  dsimp only; rw [hsum, hshl, bv_max_csel_hi (by omega) (by omega),
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show BitVec.zeroExtend 64 8#32 = BitVec.ofNat 64 8 from rfl, bv_max_csel_hi hm1_lt (by omega)]
  rfl

private theorem uninit24_split3 (p : BitVec 64) :
    ptsToUninit p 24 ⊢ (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]
  exact Entails.rfl

private theorem u64_triple_to_uninit24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]
  iMod (ptsToU64_to_uninit p w0) with [h0] as hu0
  iMod (ptsToU64_to_uninit (p + 8#64) w1) with [h1] as hu1
  iMod (ptsToU64_to_uninit (p + 16#64) w2) with [h2] as hu2
  iDestruct (ptsToUninit_merge (addr := p) (m := 8) (n := 8)) with [hu0 hu1] as hu16
  iDestruct (ptsToUninit_merge (addr := p) (m := 16) (n := 8)) with [hu16 hu2] as hu24
  iModIntro; iExact hu24

private def finishGrowCallSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa subStackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := 32 + subStackNeed)
    (pre := fun x0 x1 x2 x3 =>
      let newReq := x3.toNat
      ⌜x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
        x1 = BitVec.ofNat 64 oldCap ∧ x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
        oldCap ≤ newReq ∧ RatchetGrowBudgetOk oldCap newReq pa sa⌝ ∗
      ptsToUninit outPtr 24 ∗
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗ block oldPtr oldCap) ∗
      heap pa sa)
    (post := fun _ _ _ x3 _ =>
      let newReq := x3.toNat
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        block newPtr newReq ∗
        heap (ratchetGrowPhysAfter oldCap newReq pa) (ratchetGrowSlotsAfter oldCap newReq sa))

private theorem finish_grow_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64)
      (finishGrowCallSpec m.Heap m.Block outPtr oldPtr oldCap bs physAvail slotsAvail (ratchetRawVecSubStackNeed m)) := by
  rw [BitVec.add_zero]
  change ctx ⊢ FnSpecAt onExit (pl.atomAddr ratchetFinishGrowAtom.id) _
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded ratchetFinishGrowAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers ratchetFinishGrowAtom.id))
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
    ratchetFinishGrowAtom cliSpqrRatchetFinishGrowMachCFG cliSpqrRatchetFinishGrowHints
    cliSpqrRatchetFinishGrowIR
    (finishGrowCallSpec m.Heap m.Block outPtr oldPtr oldCap bs physAvail slotsAvail (ratchetRawVecSubStackNeed m))
    (ratchetRawVecSubStackNeed m) hcode hven cliSpqrRatchetFinishGrow_decompiled ?_
    (hstack := by dsimp only [finishGrowCallSpec, CallSpec.fn4, CallSig.c, cliSpqrRatchetFinishGrowHints])
    (hchkShape := by dsimp only [finishGrowCallSpec, CallSpec.fn4, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [finishGrowCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, RatchetGrowBudgetOk]
  iDestruct hpre as [%hp [hout [hold hheap]]]
  rcases hp with ⟨hx0, hout_nz, hout24, hx1, hx2, hold_nz, hbsOld, holdNew, hnew1, hnewMax, hcost⟩
  subst a0 a1 a2
  have hlt63 : a3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have ha3_ofNat : BitVec.ofNat 64 a3.toNat = a3 := by simp
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_steps; wp_branch hbit63
  · exfalso; rw [show a3 = BitVec.ofNat 64 a3.toNat by simp, BitVec.getLsbD_ofNat] at hbit63
    simp [Nat.testBit_lt_two_pow hlt63] at hbit63
  · wp_steps; wp_branch hold0
    · have holdCap0 : oldCap = 0 := by rw [← hold_tn, beq_iff_eq.mp hold0]; rfl
      subst holdCap0
      have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs_nil
      simp only [↓reduceIte] at hcost
      wp_steps; wp_branch hnew0
      · exfalso; have h30 : a3.toNat = 0 := by rw [beq_iff_eq.mp hnew0]; rfl
        omega
      · wp_steps
        iDestruct (fnSpecAt_of_abiCallOk_c 0 0 (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)) with [#hctx] as #hshim
        wp_call
        dsimp only [CallSpec.ofAbiSpec, rustNoAllocShimSpec, CallSig.c]
        iSplitL []
        · iFrame!
        · iIntros hCallPost; iClear hshim; iClear hCallPost
          wp_steps
          iDestruct (fnSpecAt_of_abiCallOk_c 2 1 (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm))
            with [#hctx] as #halloc
          wp_call
          · dsimp only [CallSpec.ofAbiSpec, CallSig.c, rdlAllocSpec, ratchetRawVecSubStackNeed]; exact Nat.le_max_left _ _
          · dsimp only [CallSpec.ofAbiSpec, rdlAllocSpec, CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
            rw [show List.take 2 (List.finRange 8) = [0, 1] by decide,
                show List.take 1 (List.finRange 8) = [0] by decide]
            dsimp only [CallSig.regsOfVals, List.map, List.foldl, AtomSep.ABI.V2.RegLoc.write,
              AtomSep.ABI.V2.writeGpr8, AtomSep.ABI.V2.AbiVal.as64]
            iSplitL [hheap]
            · iFrame!
            · iIntros %newPtr hCallPost; iClear halloc
              iDestruct hCallPost as [%hnp [hnewUn [hnewBlk hheap]]]
              rcases hnp with ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
              wp_steps; wp_branch hnz
              · iDestruct (uninit24_split3 outPtr) with [hout] as [ho0 [ho8 ho16]]
                wp_steps
                rw [show BitVec.zeroExtend 64 16#32 = 16#64 from rfl]
                wp_steps; wp_ret_raw
                dsimp only [ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
                simp only [↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, ha3_ofNat]
                rw [AtomSep.sepConj_emp]
                iExists newPtr
                rw [AtomSep.ptsTo_nil newPtr .full]
                iFrame!
              · exfalso; exact hnp_ne (bne_eq_false_iff_eq.mp hnz)
    · have holdCapNe : oldCap ≠ 0 := fun h0 => by subst h0; simp at hold0
      simp only [holdCapNe, ↓reduceIte] at hcost
      simp only [holdCapNe, ↓reduceIte]
      iDestruct hold as [hobs [hou hoblk]]
      wp_steps
      iDestruct (fnSpecAt_of_abiCallOk_c 4 1
        (hrt.rust_realloc_ok m oldPtr bs oldCap physAvail slotsAvail hrt_ctx hm)) with [#hctx] as #hrealloc
      wp_call
      · dsimp only [CallSpec.ofAbiSpec, CallSig.c, rdlReallocGrowSpec, ratchetRawVecSubStackNeed]
        exact Nat.le_max_right _ _
      · dsimp only [CallSpec.ofAbiSpec, rdlReallocGrowSpec, CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
        rw [show List.take 4 (List.finRange 8) = [0, 1, 2, 3] by decide,
            show List.take 1 (List.finRange 8) = [0] by decide]
        dsimp only [CallSig.regsOfVals, List.map, List.foldl, AtomSep.ABI.V2.RegLoc.write,
          AtomSep.ABI.V2.writeGpr8, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hobs hou hoblk hheap]
        · iFrame!
          exact ⟨hold_nz, hnew1, hbsOld, holdNew, hnew1, hnewMax, hcost.1, hcost.2⟩
        · iIntros %newPtr hCallPost; iClear hrealloc
          iDestruct hCallPost as [%hnp [hnbs [hnu [hnblk hheap]]]]
          rcases hnp with ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
          wp_steps; wp_branch hnz
          · iDestruct (uninit24_split3 outPtr) with [hout] as [ho0 [ho8 ho16]]
            wp_steps
            rw [show BitVec.zeroExtend 64 16#32 = 16#64 from rfl]
            wp_steps; wp_ret_raw
            dsimp only [ratchetGrowPhysAfter, ratchetGrowSlotsAfter]
            simp only [holdCapNe, ↓reduceIte, ha3_ofNat]
            rw [AtomSep.sepConj_emp]
            iExists newPtr; iFrame!
          · exfalso; exact hnp_ne (bne_eq_false_iff_eq.mp hnz)

/-- Unified `Vec<u8>`-header `AbiCallOk` for `ratchetDoReserveAtom` (`oldCap = 0` or `1 ≤ oldCap`). -/
theorem ratchet_do_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (ratchetDoReserveSpec m.Heap m.Block selfPtr oldCap bs physAvail slotsAvail
        (ratchetRawVecSubStackNeed m)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded ratchetDoReserveAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers ratchetDoReserveAtom.id))
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    ratchetDoReserveAtom cliSpqrRatchetDoReserveMachCFG cliSpqrRatchetDoReserveHints
    cliSpqrRatchetDoReserveIR
    (ratchetDoReserveCallSpec m.Heap m.Block selfPtr oldCap bs physAvail slotsAvail (ratchetRawVecSubStackNeed m))
    (32 + ratchetRawVecSubStackNeed m) hcode hven cliSpqrRatchetDoReserve_decompiled ?_
    (hstack := by dsimp only [ratchetDoReserveCallSpec, CallSpec.fn3, CallSig.c, cliSpqrRatchetDoReserveHints]; omega)
    (hchkShape := by dsimp only [ratchetDoReserveCallSpec, CallSpec.fn3, CallSig.c]; decide)
  v2_start as [#hctx [hpre hab0]]
  dsimp only [ratchetDoReserveCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, RatchetGrowBudgetOk]
  iDestruct hpre as [%hp [hvec hheap]]
  rcases hp with ⟨hx0, hnew1, hcapMax, hcost⟩
  subst a0
  dsimp only [RustVecU8CapOwn]
  iDestruct hvec as ⟨%oldPtr, [%hv [hcap [hptr [hlen hold]]]]⟩
  rcases hv with ⟨hself24, hbsOld, hold63, holdNe, holdBnd⟩
  let newCap := rawVecGrowCap oldCap (a1.toNat + a2.toNat)
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le : a1.toNat + a2.toNat ≤ newCap := rawVecGrowCap_ge_req oldCap _
  have hdbl_le : 2 * oldCap ≤ newCap := rawVecGrowCap_ge_double oldCap _
  have hnew_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨hab0_nz, hab0_bnd⟩ : allocaBase 0 ≠ 0#64 ∧ (allocaBase 0).toNat + 24 ≤ 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := hab 0 24 rfl
    exact ⟨h1, Nat.le_trans h2 (by decide : USER_VA_LIMIT ≤ 2 ^ 64)⟩
  wp_steps; wp_branch hovf
  · exfalso; rw [AtomSep.conditionHolds_CS_addPState] at hovf; have := of_decide_eq_true hovf; omega
  · dsimp only [ptsToU64]
    wp_steps
    rw [rawVecGrowCap_csel_hi hcapMax]
    iDestruct (finish_grow_fnSpecAt m (allocaBase 0) oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt_ctx hm hrt)
      with [#hctx] as #hfg
    wp_call
    dsimp only [finishGrowCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hab0 hold hheap]
    · iFrame!
      have hmod : rawVecGrowCap oldCap (a1.toNat + a2.toNat) % 18446744073709551616 =
          rawVecGrowCap oldCap (a1.toNat + a2.toNat) := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact ⟨hab0_nz, by omega, holdNe, hbsOld, by omega, hnew1, hcapMax, hcost⟩
    · iIntros %_rfg hCallPost; iClear hfg
      iDestruct hCallPost as ⟨%newPtr, [%hnp [ho0 [ho8 [ho16 [hnbs [hnu [hnblk hheap]]]]]]]⟩
      rcases hnp with ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch htag
      · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at htag; simp at htag
      · wp_steps
        rw [hnew_tn] at hnp_bnd; rw [hnew_tn]
        iMod (u64_triple_to_uninit24 (allocaBase 0) 0#64 newPtr (BitVec.ofNat 64 newCap))
          with [ho0 ho8 ho16] as hab0'
        wp_ret_raw
        have hnew_ne0 : rawVecGrowCap oldCap (a1.toNat + a2.toNat) ≠ 0 := by omega
        iFrame!
        iExists newPtr
        simp only [hnew_ne0, ↓reduceIte]
        iFrame!
        exact ⟨by omega, by omega, by omega, hnp_ne, hnp_bnd⟩

end LibsignalBinary.Proofs.Cli.SpqrSendRawVec
