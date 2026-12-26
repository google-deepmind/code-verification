/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbClearDropCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `hashbrown_drop` (`CaseStudies.Hashbrown.Proofs.X86.Drop`)

Verifies `hbDropAtom` directly from `hashbrown_dropLowerCert`:
- When `entries = []` (`bucketMask = 0`), returns immediately without calling `__rust_dealloc`
  and releases the 32-byte header as `ptsToUninit mapPtr 32`.
- When `entries ≠ []` (`buckets = 2^k ≥ 4`), collapses all `buckets` bucket slots and the
  `(buckets + 16)`-byte control region into `ptsToUninit allocBase (17 * buckets + 16)` and
  tail-calls `__rust_dealloc(allocBase, 17 * buckets + 16, 16)`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbClearDropCerts
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

private theorem drop_size_arith {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := 2 ^ k
    let mask := BitVec.ofNat 64 (b - 1)
    ((mask <<< 4) + mask) + 0x21#64 = BitVec.ofNat 64 (tableAllocBytes16 b) := by
  intro b mask
  have hge4 : 4 ≤ b := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have hle : b ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  dsimp only [mask, tableAllocBytes16]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hmod1 : (b - 1) % 2 ^ 64 = b - 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (b - 1) * 2 ^ 4 % 2 ^ 64 = 16 * (b - 1) := by
    rw [show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, Nat.shiftLeft_eq, hmod2]
  have h33 : 0x21 % 2 ^ 64 = 33 := by decide
  rw [h33]
  rw [Nat.mod_eq_of_lt (by omega : 16 * (b - 1) + (b - 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * (b - 1) + (b - 1) + 33 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 17 * b + 16 < 2 ^ 64)]
  omega

private theorem drop_ptr_arith {k : Nat} (ctrl : BitVec 64) (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := 2 ^ k
    let mask := BitVec.ofNat 64 (b - 1)
    (ctrl - (mask <<< 4)) + 0xfffffffffffffff0#64 = ctrl - BitVec.ofNat 64 (16 * b) := by
  intro b mask
  have hge4 : 4 ≤ b := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have hle : b ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  have hsh : mask <<< 4 = BitVec.ofNat 64 (16 * b - 16) := by
    dsimp only [mask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), show (2 : Nat) ^ 4 = 16 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h16 : BitVec.ofNat 64 (16 * b) = BitVec.ofNat 64 (16 * b - 16) + 16#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [hsh, h16]; bv_omega

public section

set_option maxRecDepth 4000 in
/-- Whole-atom ProofLib V5 proof of `hashbrown_drop`. -/
theorem hbDrop_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (deallocStackNeed : Nat)
    (hStack : deallocStackNeed ≤ 2048)
    (hCode : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (hDealloc : ∀ (ptr size : BitVec 64),
      FnSpecAt runCfg (pl.symAddr rustDeallocSym) ctx
        (rustDeallocFnSpec M ptr size 16#64 netBudget liveUsed 1 sc deallocStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr hbDropAtom.id) ctx
      (hbDropFnSpec M mapPtr entries m netBudget liveUsed sc 2048 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr hbDropAtom.id else pl.symAddr rustDeallocSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧
        ∃ ptr size : BitVec 64, sp = rustDeallocV4Spec M ptr size 16#64 netBudget liveUsed 1 sc
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else deallocStackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_dropCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, ptr, size, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk
      exact hDealloc ptr size
    · exact hashbrown_dropLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [hashbrown_dropCert, List.mem_singleton] at hc
            subst hc; exact ⟨hDeallocDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [hashbrown_dropCert, List.mem_singleton] at hc
            subst hc; simpa [env, hashbrown_dropCert] using hStack
          dataRefAddrs := fun _ hd => by simp [hashbrown_dropCert] at hd }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [hbDropV4Spec]; split
  · rename_i p a1 a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hp, hLiveLe, hUsedLe⟩ => ?_; subst hp
    unfold U64MapOwn
    refine X86.Entails.trans (by sep_perm) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun h => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv16 entries h.growthLeft.toNat h.items.toNat ∧ Pure.RefinesAssocMap entries m⌝ ∗
       (rawMapHdrOwn p .full h ∗ TableBackingOwn M.Block h entries ∗
        M.Pool netBudget liveUsed (liveTableCount entries) sc))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    cases hEmpty : entries.isEmpty with
    | true =>
      have hNil : entries = [] := List.isEmpty_iff.mp hEmpty
      subst hNil
      simp only [TableBackingOwn, List.isEmpty_nil, ↓reduceIte, HbAllocModel.liveCost,
        liveTableCount_nil, Nat.sub_zero]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜True ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
          h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 16 = 0 ∧ h.ctrl.toNat + 16 ≤ 2 ^ 64⌝ ∗
         (rawMapHdrOwn p .full h ∗
          X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          M.Pool netBudget liveUsed 0 sc))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, hMask, _, _, _, _, _⟩ => ?_
      refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
      simp only [X86AtomCert.toMidFn, hashbrown_dropCert]
      rw [show hashbrown_dropL2Fn.allocas = [] from rfl, midAllocaRes_nil, x86V4Arch.logic.sepConj_emp]
      unfold rawMapHdrOwn X86.ptsToU64
      prog_steps
      rw [hMask]
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps
      have hHdr : (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ⊢
          |==> X86.ptsToUninit p 32 := by
        simpa [rawMapHdrOwn, X86.ptsToU64, hMask] using rawMapHdrOwn_to_uninit p h
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
         M.Pool netBudget liveUsed 0 sc ∗ X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hHdr) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.emp ∗ X86.ptsToUninit p 32 ∗ M.Pool netBudget liveUsed 0 sc) ∗
         X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY))) ?_
      exact X86.sepConj_elim_left _ _
    | false =>
      have hNeNil : entries ≠ [] := fun h0 => by rw [h0] at hEmpty; simp at hEmpty
      rcases hInv with ⟨hNil, _, _⟩ | ⟨k, hk2, hk30, hLenK, _, _, _, _⟩
      · exact False.elim (hNeNil hNil)
      have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
      have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hpow30 : 2 ^ 30 = 1073741824 := by decide
      simp only [TableBackingOwn, hEmpty, Bool.false_eq_true, ↓reduceIte, HbAllocModel.liveCost,
        liveTableCount] at hLiveLe ⊢
      let buckets := entries.length
      let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
      let req := tableAllocBytes16 buckets
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
          allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
          h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
          allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧
          allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
         (rawMapHdrOwn p .full h ∗ M.Block allocBase req ∗
          TableBucketsOwn h.ctrl entries ∗
          X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte)) ∗
          M.Pool netBudget liveUsed 1 sc))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ => ?_
      -- Collapse backing buckets + control bytes into `ptsToUninit allocBase req` via `wpProgCall_bupd`
      have hCtrlLen : (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte)).length = buckets + 16 :=
        mirrorCtrlBytes16_length (by simp [buckets]) (by rw [show buckets = 2 ^ k from hLenK]; exact pow2_ge_four_cases hk2)
      have hCollapse : (TableBucketsOwn h.ctrl entries ∗
          X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte))) ⊢
          |==> X86.ptsToUninit allocBase req := by
        have hB := tableBucketsOwn_to_uninit h.ctrl entries (by omega)
        have hC : X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte)) ⊢
            |==> X86.ptsToUninit h.ctrl (buckets + 16) := by
          simpa [hCtrlLen] using X86.ptsTo_to_uninit h.ctrl (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte))
        refine X86.Entails.trans (X86.sepConj_mono hB hC) ?_
        refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
        have hReqSplit : req = 16 * buckets + (buckets + 16) := by dsimp [req, tableAllocBytes16]; omega
        have hCtrlEq : allocBase + BitVec.ofNat 64 (16 * buckets) = h.ctrl := by
          dsimp only [allocBase]; bv_omega
        have hJoinU : X86.ptsToUninit allocBase req =
            (X86.ptsToUninit allocBase (16 * buckets) ∗ X86.ptsToUninit h.ctrl (buckets + 16)) := by
          rw [hReqSplit, X86.ptsToUninit_add (by omega), hCtrlEq]
        rw [hJoinU]
        exact X86.Entails.rfl
      refine wpProgCall_bupd (A := x86V4Arch)
        (Q := rawMapHdrOwn p .full h ∗ M.Block allocBase req ∗ X86.ptsToUninit allocBase req ∗
          M.Pool netBudget liveUsed 1 sc)
        (by
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((TableBucketsOwn h.ctrl entries ∗
              X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte))) ∗
             (rawMapHdrOwn p .full h ∗ M.Block allocBase req ∗ M.Pool netBudget liveUsed 1 sc))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapse) ?_
          exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
      refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
      simp only [X86AtomCert.toMidFn, hashbrown_dropCert]
      rw [show hashbrown_dropL2Fn.allocas = [] from rfl, midAllocaRes_nil, x86V4Arch.logic.sepConj_emp]
      unfold rawMapHdrOwn X86.ptsToU64
      prog_steps
      have hMaskNe0 : (h.bucketMask == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0
        have hNat := congrArg BitVec.toNat h0
        rw [hMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
        simp at hNat; omega
      rw [hMaskNe0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      have hSizeEq : ((h.bucketMask <<< 4) + h.bucketMask) + 0x21#64 = BitVec.ofNat 64 req := by
        dsimp only [req]
        rw [hMask, show buckets = 2 ^ k from hLenK]
        exact drop_size_arith hk2 hk30
      have hPtrEq : (h.ctrl - (h.bucketMask <<< 4)) + 0xfffffffffffffff0#64 = allocBase := by
        dsimp only [allocBase]
        rw [hMask, show buckets = 2 ^ k from hLenK]
        exact drop_ptr_arith h.ctrl hk2 hk30
      have hReqNat : (BitVec.ofNat 64 req).toNat = req := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [req, tableAllocBytes16]; omega)]
      have hSwissReq : IsSwissTableReq16 req := ⟨k, hk2, hk30, by dsimp [req, buckets]; rw [hLenK]⟩
      refine wpProgTerm_tailCall_bupd (A := x86V4Arch)
        (Q := X86.ptsToUninit p 32 ∗ M.Block allocBase req ∗ X86.ptsToUninit allocBase req ∗
          M.Pool netBudget liveUsed 1 sc)
        (by
          have hHdr : (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
              X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
              X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ⊢
              |==> X86.ptsToUninit p 32 := rawMapHdrOwn_to_uninit p h
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
              X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
              X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
             (M.Block allocBase req ∗ X86.ptsToUninit allocBase req ∗ M.Pool netBudget liveUsed 1 sc))) ?_
          exact X86.Entails.trans (X86.sepConj_mono_left _ hHdr) (X86.bupd_frame_r _ _)) ?_
      refine wpProgCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1) (cc := ccSysv6)
        (spec := rustDeallocV4Spec M allocBase (BitVec.ofNat 64 req) 16#64 netBudget liveUsed 1 sc)
        (F := X86.ptsToUninit p 32)
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, allocBase, BitVec.ofNat 64 req, rfl⟩ ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [rustDeallocV4Spec, envGetList, envGet]; norm_l2_alias
        simp only [List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hReqNat]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((M.Block allocBase req ∗ X86.ptsToUninit allocBase req ∗ M.Pool netBudget liveUsed 1 sc) ∗
           X86.ptsToUninit p 32)) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.pure_sepConj_intro_left
          ⟨hPtrEq, hSizeEq, trivial, hBaseNe, trivial, hSwissReq, Nat.le_refl 1, hLiveLe, hUsedLe⟩
          X86.Entails.rfl
      · intro _
        change (_ ∗ _) ⊢ _
        dsimp only [rustDeallocV4Spec]
        rw [hReqNat]
        refine X86.Entails.trans ?_ (X86.bupd_intro _)
        change (_ ∗ _) ⊢ (X86.emp ∗ _)
        sep_perm
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
