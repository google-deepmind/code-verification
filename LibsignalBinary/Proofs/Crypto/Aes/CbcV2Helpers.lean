/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs

/-!
# Shared ProofLib V2 Lifting & Callee Helpers for AES-256-CBC (`Crypto.Aes.CbcV2Helpers`)

Internal V2 helpers shared between `Crypto.Aes.CbcEnc` and `Crypto.Aes.CbcDec`:
- `rdlAllocUninitSpec` / `abiCallOk_rdlAllocUninit_of_zeroed`
- `expandKeyVoidSpec` / `armv8_expand_key_void_ok`
- `ptsTo_eq_ptsToU128`
- `liftFn_abiCallOk_v2_sret6_mod16` (sret + 6-arg V2 lifting bridge preserving `AllocaBaseBoundsMod16Ok`)

Imported via private `import` only by `CbcEnc` and `CbcDec` (never re-exported through `CbcDefs`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails ptsTo ptsToUninit
  ptsToU128 sepConj_assoc sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pers_eq_self pers_dup_box bupd_frame_l bupd_frame_r
  ptsTo_uninit_of_full)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok IRFn IRCallSpec Val)
open VDec.Lift (FnMachCFG FnHints FrameLayout FnAbiBridgeSp checkFnDecompiled
  checkFnDecompiled_withMaxCalleeStack allocaBaseOf allocaBaseOf_nonNull allocaBaseOf_mod16
  liftFnAtom_sound_tail_gotAt_sp_on)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocZeroedSpec)
open CryptoGames.CBC (bytesToBlock)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (armv8ExpandKey roundKeys15At)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (leBytes128_eq_u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom armv8ExpandKey15UninitSpec
  armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcHwCtx u128ToBytesLE_eq_blockToBytesLE blockToBytesLE_bytesToBlock)

/-- Uninitialized-output variant of `rdlAllocZeroedSpec` (via `bupd` weakening on the zeroed buffer). -/
@[expose] def rdlAllocUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxReq ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      mallocPhysCost rb.x0.toNat ≤ physAvail ∧ mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗ heap physAvail slotsAvail
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x0.toNat ∗ block rb'.x0 rb.x0.toNat ∗
    heap (physAvail - mallocPhysCost rb.x0.toNat) (slotsAvail - mallocSlotsCost rb.x0.toNat)

/-- Weaken `rdlAllocZeroedSpec` to `rdlAllocUninitSpec` by forgetting the zero bytes via `bupd`. -/
theorem abiCallOk_rdlAllocUninit_of_zeroed {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {maxReq physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.elim_post_bupd (AbiCallOk.conseq
    (spec := rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)
    (spec' := { rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed with
      post := fun rb rb' => AtomSep.bupd ((rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed).post rb rb') })
    (le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hok)
  dsimp only [rdlAllocZeroedSpec, rdlAllocUninitSpec]
  have hu : ptsTo rb'.x0 .full (List.replicate rb.x0.toNat 0#8) ⊢ AtomSep.bupd (ptsToUninit rb'.x0 rb.x0.toNat) := by
    have h := ptsTo_uninit_of_full rb'.x0 (List.replicate rb.x0.toNat 0#8); rwa [List.length_replicate] at h
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hu))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _))

/-- Void-return `AbiSpec` for ARMv8 key expansion into an uninitialized 240B round-key buffer. -/
@[expose] def expandKeyVoidSpec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb => ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗ (ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ _ => roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes

/-- `armv8ExpandKeyAtom` satisfies `expandKeyVoidSpec` under any context entailing `AesCbcHwCtx pl`. -/
theorem armv8_expand_key_void_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hc : ctx ⊢ AesCbcHwCtx pl)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) ctx (expandKeyVoidSpec outPtr keyPtr dqKey keyBytes) :=
  AbiCallOk.conseq (spec := armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes) (le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [armv8ExpandKey15UninitSpec, expandKeyVoidSpec]; sep_cancel)
    (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_expand_key15_uninit_atom_ok onExit pl outPtr keyPtr dqKey keyBytes))

/-- Reinterpret a 16-byte `ptsTo` slice as `ptsToU128` at `bytesToBlock bs`. -/
theorem ptsTo_eq_ptsToU128 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo addr dq bs = ptsToU128 addr dq (bytesToBlock bs) := by
  unfold ptsToU128; rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, blockToBytesLE_bytesToBlock h]

private def unpackArgs7 : List Val → Option (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] => some (sret, a0, a1, a2, a3, a4, a5)
  | _ => none

private theorem unpackArgs7_eq {args : List Val} {sret a0 a1 a2 a3 a4 a5 : BitVec 64}
    (h : unpackArgs7 args = some (sret, a0, a1, a2, a3, a4, a5)) :
    args = [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] := by
  unfold unpackArgs7 at h
  split at h <;> cases h; rfl

private theorem valsMatchEntryLocs_sret6 {rb0 : AtomSep.MachineRegs} {args : List Val}
    (hvm : VDec.Lift.valsMatchEntryLocs rb0
      [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
       (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)] args) :
    args = [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5] := by
  cases args with | nil => exact False.elim hvm | cons v8 t =>
    cases v8 with | i64 x8 => _ | _ => exact False.elim hvm
    cases t with | nil => exact False.elim hvm.2 | cons v0 t =>
      cases v0 with | i64 x0 => _ | _ => exact False.elim hvm.2
      cases t with | nil => exact False.elim hvm.2.2 | cons v1 t =>
        cases v1 with | i64 x1 => _ | _ => exact False.elim hvm.2.2
        cases t with | nil => exact False.elim hvm.2.2.2 | cons v2 t =>
          cases v2 with | i64 x2 => _ | _ => exact False.elim hvm.2.2.2
          cases t with | nil => exact False.elim hvm.2.2.2.2 | cons v3 t =>
            cases v3 with | i64 x3 => _ | _ => exact False.elim hvm.2.2.2.2
            cases t with | nil => exact False.elim hvm.2.2.2.2.2 | cons v4 t =>
              cases v4 with | i64 x4 => _ | _ => exact False.elim hvm.2.2.2.2.2
              cases t with | nil => exact False.elim hvm.2.2.2.2.2.2 | cons v5 t =>
                cases v5 with | i64 x5 => _ | _ => exact False.elim hvm.2.2.2.2.2.2
                cases t with | cons _ _ => exact False.elim hvm.2.2.2.2.2.2.2 | nil =>
                  dsimp only [VDec.Lift.valsMatchEntryLocs, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr] at hvm
                  rcases hvm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩; rfl

/-- VDec V2 lifting bridge preserving `AllocaBaseBoundsMod16Ok` for `sret + 6`-arg void functions. -/
theorem liftFn_abiCallOk_v2_sret6_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (abi : AbiSpec) (mcs : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true) (hall64 : hints.allBlockIn64 = true)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true)
    (hstrong : VDec.V2.allSigsStrong m.symSigs = true)
    (hentry0 : m.entryOff = 0) (hnoGot : m.gotTargets = [])
    (hstack : abi.stackNeed = hints.layout.frameSize + mcs)
    (hentry : hints.blockIns[m.entry]? = some (hints.blockIns[0]!))
    (hsret : (hints.blockIns[0]!).ssaLocs =
      [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
       (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)])
    (hret : hints.retRegs = []) (hvret : hints.retVRegs = [])
    (halloc : fn.allocas = hints.layout.allocaSizes) (halloc_ne : fn.allocas.isEmpty = false)
    (hpre_only : ∀ rb, abi.pre rb = abi.pre { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 })
    (hpost_only : ∀ rb rb', abi.post { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } {} = abi.post rb rb')
    (hok : ∀ ab sret a0 a1 a2 a3 a4 a5,
      AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs ab →
      (ctx ∗ abi.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗
        VDec.IR.allocasUninit ab fn.allocas 0) ⊢
      wpBlock onExit (CallCfg.ofFn pl m hints mcs .sysv) fn ab
        (fun _ => abi.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {} ∗
          VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5]
        (fun _ => abi.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {})) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abi := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
  let cfg := CallCfg.ofFn pl m hints mcs .sysv
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let bridgeAbi : AbiSpec := { stackNeed := abi.stackNeed, pre := fun rb => ctx ∗ abi.pre rb, post := abi.post }
  let irSpec : BitVec 64 → IRCallSpec := fun _ =>
    { pre := fun args => match unpackArgs7 args with
        | some (sret, a0, a1, a2, a3, a4, a5) =>
            ctx ∗ abi.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
        | none => ⌜False⌝
      post := fun args rv =>
        if cfg.validRets rv then
          match unpackArgs7 args with
          | some (sret, a0, a1, a2, a3, a4, a5) =>
              abi.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {}
          | none => ⌜False⌝
        else ∃ₛ R : SepProp, R }
  have hbridge : FnAbiBridgeSp hints' (hints.blockIns[0]!) irSpec bridgeAbi .sysv :=
    { stackEq := by simp [hints', bridgeAbi, hstack]
      pre_ok := fun rb0 => by
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 (hints.blockIns[0]!).ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a)
          [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5])
        refine pure_sepConj_intro_left (by rw [hsret]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) ?_
        dsimp only [bridgeAbi, irSpec, unpackArgs7]; rw [← hpre_only rb0]; exact Entails.rfl
      post_ok := fun rb0 rb' args retVals _ hvm hrv => by
        rw [hsret] at hvm
        have hargs := valsMatchEntryLocs_sret6 hvm
        subst hargs
        have hr0 : retVals = [] := by
          simp only [hints', hret, hvret, VDec.Lift.valsMatchRetLocs] at hrv
          cases retVals with | nil => rfl | cons _ _ => exact False.elim hrv
        subst hr0
        have hv : cfg.validRets [] = true := by
          simp [cfg, CallCfg.ofFn, hret, hvret, VDec.V2.CallCfg.validRets, VDec.V2.validRetsG, VDec.V2.validRetValsBoolG]
        dsimp only [irSpec, bridgeAbi, unpackArgs7]; simp only [hv, ↓reduceIte]; rw [hpost_only]; exact Entails.rfl }
  have hinv : ∀ sp0 : BitVec 64, hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat → sp0.toNat % 16 = 0 →
      (∀ i sz, hints'.layout.allocaSizes[i]? = some sz → (allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs (allocaBaseOf hints'.layout sp0) := by
    intro sp0 hvalid hcap hsp16 hva
    refine ⟨fun i sz hi => ?_, fun i off hi => allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp16 i off hi⟩
    rw [halloc] at hi; exact ⟨(allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩
  have hirOk : ∀ sp0 : BitVec 64, VDec.IR.IRFnOkWith (AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs) fn callees (irSpec sp0) := by
    intro _ ab args hab
    cases hfa : fn.allocas with
    | nil => rw [hfa] at halloc_ne; exact absurd halloc_ne (by decide)
    | cons a0sz aRest =>
      cases hup : unpackArgs7 args with
      | none =>
        dsimp only [irSpec]; rw [hup]
        exact VDec.IR.IRReaches.pure_left False.elim
      | some v =>
        rcases v with ⟨sret, a0, a1, a2, a3, a4, a5⟩
        have hargs := unpackArgs7_eq hup
        subst hargs
        have hir := VDec.V2.wpBlock_sound (hok ab sret a0 a1 a2 a3 a4 a5 hab)
        rw [halloc_ne, hfa] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_)
          (VDec.IR.IRReaches.conseq (by dsimp only [irSpec, unpackArgs7]; rw [sepConj_assoc]; exact Entails.rfl) hir)
        · dsimp only [irSpec, unpackArgs7, Bool.false_eq_true, ↓reduceIte, cfg]
          cases (CallCfg.ofFn pl m hints mcs .sysv).validRets rv
          · exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
          · exact Entails.rfl
        · dsimp only [irSpec, unpackArgs7, cfg]
          cases (CallCfg.ofFn pl m hints mcs .sysv).validRets rv
          · exact Entails.rfl
          · exact Entails.rfl
  have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs)
    atom m hints' fn (fun _ => callees) irSpec bridgeAbi (hints.blockIns[0]!)
    hcode (fun _ ht => by rw [hnoGot] at ht; cases ht)
    (VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled (checkFnDecompiled_withMaxCalleeStack mcs hdec) hentry0)
    hall64 hentry (VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven (VDec.V2.allSigsStrong_ok hstrong))
    hbridge hinv hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [hentry0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ (ctx ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_eq_self ctx).symm)
      (Entails.trans (Entails.of_eq (pers_dup_box _)) (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  simp only [bridgeAbi, sepConj_assoc]
  rw [sepConj_left_comm ctx (AtomSep.regsOwn rb), sepConj_left_comm ctx (AtomSep.StackBelow rb.sp cap)]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers
