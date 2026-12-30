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
# ProofLib V5 Proof of `hashbrown_clear` (`CaseStudies.Hashbrown.Proofs.X86.Clear`)

Verifies `hbClearAtom` directly from `hashbrown_clearLowerCert` (including GOT-indirect `memset`):
- Fast path (`items = 0`): returns immediately without touching memory (`m = []`).
- Non-empty path (`items ≠ 0`, `buckets = 2^k ≥ 4`): resets all bucket slots to `.empty`,
  fills `[ctrl, ctrl + buckets + 16)` with `0xff` via `memset`, and updates `growthLeft :=
  fullCapacity buckets`, `items := 0`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbClearDropCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

private theorem clear_memset_len {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    (BitVec.ofNat 64 (2 ^ k - 1) + 0x11#64).toNat = 2 ^ k + 16 := by
  have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), show 0x11 % 2 ^ 64 = 17 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem clear_growthLeft_arith {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k - 1)
    let b := mask + 1#64
    let g := (b &&& 0xfffffffffffffff8#64) - (b >>> 3)
    (if mask < 8#64 then mask else g) = BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  intro mask b g
  have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  have hbEq : b = BitVec.ofNat 64 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [b, mask, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show 1 % 2 ^ 64 = 1 by decide,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [fullCapacity_of_buckets_x86 hk2]
  have hltIff : (mask < 8#64) ↔ (2 ^ k < 9) := by
    simp only [BitVec.lt_def, mask, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show 8 % 2 ^ 64 = 8 by decide]; omega
  by_cases hlt : 2 ^ k < 9
  · have hmlt : mask < 8#64 := hltIff.mpr hlt
    simp only [hmlt, hlt, ↓reduceIte, mask]
  · have hmnlt : ¬ (mask < 8#64) := fun hm => hlt (hltIff.mp hm)
    simp only [hmnlt, hlt, ↓reduceIte]
    have hge16 : 16 ≤ 2 ^ k := by
      rcases pow2_ge_four_cases hk2 with h4 | h8 | h16
      · omega
      · omega
      · exact h16
    have hd8 : 8 ∣ 2 ^ k := by
      have hk4 : 4 ≤ k := by
        by_cases hlt4 : k < 4
        · have : k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl <;> omega
        · omega
      have hsplit : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show 3 + (k - 3) = k by omega]
      exact ⟨2 ^ (k - 3), hsplit⟩
    have hAnd : b &&& 0xfffffffffffffff8#64 = b := by
      rw [hbEq]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases hi3 : i < 3
      · have hzero : (2 ^ k).testBit i = false := by
          rcases hd8 with ⟨q, hq⟩
          rw [hq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 8 * q / 2 ^ i = 2 ^ (3 - i) * q := by
            have h8 : 8 = 2 ^ (3 - i) * 2 ^ i := by rw [← Nat.pow_add, show 3 - i + i = 3 by omega]
            rw [h8, Nat.mul_assoc, Nat.mul_comm (2 ^ i) q, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
          have heven : 2 ∣ 2 ^ (3 - i) := by
            have h1 : 1 ≤ 3 - i := by omega
            rw [show 3 - i = 1 + (3 - i - 1) by omega, Nat.pow_add]
            exact ⟨2 ^ (3 - i - 1), by simp⟩
          rcases heven with ⟨r, hr⟩
          rw [hdiv, hr, Nat.mul_assoc, Nat.mul_mod_right]; decide
        simp [hzero]
      · have hone : ∀ j : Fin 64, 3 ≤ j.val → Nat.testBit 0xfffffffffffffff8 j.val = true := by decide
        have h3 : 3 ≤ (⟨i, hi⟩ : Fin 64).val := Nat.le_of_not_lt hi3
        simp [hone ⟨i, hi⟩ h3]
    have hShr : b >>> 3 = BitVec.ofNat 64 (2 ^ k / 8) := by
      rw [hbEq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    dsimp only [g]
    rw [hAnd, hShr, hbEq]
    rcases hd8 with ⟨q, hq⟩
    have hq8 : 2 ^ k / 8 = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), hq8]; omega

public section

/-- Whole-atom ProofLib V5 proof of `hashbrown_clear`. -/
theorem hbClear_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) (memsetStackNeed : Nat)
    (hStack : memsetStackNeed + 32 ≤ 2048)
    (hCode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hMemsetGot : ctx ⊢ GotSlotFrozen pl (.sym "memset" false))
    (hMemset : ∀ (dst : BitVec 64) (oldBs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memset") ctx
        (memsetFullFnSpec dst Pure.TAG_EMPTY oldBs memsetStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr hbClearAtom.id) ctx
      (hbClearFnSpec block mapPtr entries m 2016 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s => if s = 0 then pl.atomAddr hbClearAtom.id else pl.symAddr "memset"
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧
        ∃ (dst : BitVec 64) (oldBs : List (BitVec 8)), sp = memsetFullV4Spec dst Pure.TAG_EMPTY oldBs
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else memsetStackNeed, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_clearCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysv6Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, dst, oldBs, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk
      exact hMemset dst oldBs
    · exact hashbrown_clearLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [hashbrown_clearCert, List.mem_singleton] at hc
            subst hc; exact ⟨hMemsetDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [hashbrown_clearCert, List.mem_singleton] at hc
            subst hc
            have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memset" false)) =
                AsmCore.leBytes64 (envCtx.symAddr 1) := by
              rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
            have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memset" false)) .discarded
                (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memset" false))) := hMemsetGot
            rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [hashbrown_clearCert, List.mem_singleton] at hc
            subst hc; simpa [env, hashbrown_clearCert] using hStack
          dataRefAddrs := fun _ hd => by simp [hashbrown_clearCert] at hd
          dataRefGotSlots := fun _ hd => by simp [hashbrown_clearCert] at hd
          callIndSound := fun h => by simp [hashbrown_clearCert] at h
          switchTables := fun _ hsw => by simp [hashbrown_clearCert] at hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Cc fun args => ?_
  dsimp only [hbClearV4Spec]; split
  · rename_i p a1 a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun hp => ?_; subst hp
    unfold U64MapOwn
    refine X86.sepExists_elim fun h => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    by_cases hZero : h.items = 0#64
    · -- Fast path: `items = 0` (`m = []`), returns without calling `memset`
      have hmNil : m = [] := SwissTableInv16_clear_empty_items (by simpa [hZero] using hInv) hRef
      subst hmNil
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      unfold rawMapHdrOwn X86.ptsToU64
      prog_steps_block
      rw [hZero]; simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ entries)
      refine X86.pure_sepConj_intro_left ⟨rfl, Nat.le_refl _⟩ ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
      refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv, hRef⟩ ?_
      rw [hZero]; sep_perm
    · -- Non-empty path: `items ≠ 0`, so `entries ≠ []` (`buckets = 2^k ≥ 4`)
      have hNeNil : entries ≠ [] := fun hNil => by
        have ⟨_, hi0⟩ := SwissTableInv16_items_zero_of_empty hInv hNil
        exact hZero (BitVec.eq_of_toNat_eq (by simpa using hi0))
      have hIsEmptyF : entries.isEmpty = false := by cases entries with | nil => exact False.elim (hNeNil rfl) | cons _ _ => rfl
      rcases hInv with ⟨hNil, _, _⟩ | ⟨k, hk2, hk30, hLenK, _, _, _, _⟩
      · exact False.elim (hNeNil hNil)
      have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
      have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hpow30 : 2 ^ 30 = 1073741824 := by decide
      simp only [TableBackingOwn, hIsEmptyF, Bool.false_eq_true, ↓reduceIte]
      let buckets := entries.length
      let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
      let req := tableAllocBytes16 buckets
      let oldCtrl := mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte)
      let entries' := List.replicate buckets Pure.BucketEntry.empty
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
          allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
          h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
          allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧
          allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
         (rawMapHdrOwn p .full h ∗ block allocBase req ∗
          TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full oldCtrl))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ => ?_
      -- Clear bucket slots to `entries'` via `wpProgCall_bupd` before stepping
      refine wpProgCall_bupd (A := x86V4Arch)
        (Q := rawMapHdrOwn p .full h ∗ block allocBase req ∗
              TableBucketsOwn h.ctrl entries' ∗ X86.ptsTo h.ctrl .full oldCtrl)
        (by
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (TableBucketsOwn h.ctrl entries ∗
             (rawMapHdrOwn p .full h ∗ block allocBase req ∗ X86.ptsTo h.ctrl .full oldCtrl))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (tableBucketsOwn_clear h.ctrl entries (by omega))) ?_
          exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      unfold rawMapHdrOwn X86.ptsToU64
      prog_steps_block
      have hItemsNe : (h.items == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
      rw [hItemsNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hMaskNe : (h.bucketMask == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro h0
        have hNat := congrArg BitVec.toNat h0
        rw [hMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
        simp at hNat; omega
      rw [hMaskNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      -- External `memset(h.ctrl, 0xff, h.bucketMask + 0x11)` call
      have hOldLen : oldCtrl.length = buckets + 16 :=
        mirrorCtrlBytes16_length (by simp [buckets]) (by rw [show buckets = 2 ^ k from hLenK]; exact pow2_ge_four_cases hk2)
      have hMemLen : (h.bucketMask + 0x11#64).toNat = oldCtrl.length := by
        rw [hOldLen, hMask, show buckets = 2 ^ k from hLenK]
        exact clear_memset_len hk2 hk30
      refine wpProgOps_call_ext (A := x86V4Arch) (P := P) (ext := env.toV4) (sym := 1) (cc := ccSysv6)
        (spec := memsetFullV4Spec h.ctrl Pure.TAG_EMPTY oldCtrl)
        (F := X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
              X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
              X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
              block allocBase req ∗ TableBucketsOwn h.ctrl entries')
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, h.ctrl, oldCtrl, rfl⟩ ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [memsetFullV4Spec, envGetList, envGet]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo h.ctrl .full oldCtrl ∗
           (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
            X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
            block allocBase req ∗ TableBucketsOwn h.ctrl entries'))) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.pure_sepConj_intro_left (by simp [TAG_EMPTY, hMemLen]) X86.Entails.rfl
      · intro rets
        change (_ ∗ _) ⊢ _
        dsimp only [memsetFullV4Spec]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜rets = [.int .w64 h.ctrl]⌝ ∗
           (X86.ptsTo h.ctrl .full (List.replicate oldCtrl.length Pure.TAG_EMPTY) ∗
            X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
            X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
            block allocBase req ∗ TableBucketsOwn h.ctrl entries'))) ?_
        refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
        prog_steps_block
        prog_steps_block
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
        rw [show (3 % 2 ^ 8 % 2 ^ W.w64.bits % W.w64.bits) = 3 from rfl]
        let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
        have hGlEq : (if h.bucketMask.ult 8#64 = true then h.bucketMask
            else ((h.bucketMask + 1#64) &&& 0xfffffffffffffff8#64) -
              ((h.bucketMask + 1#64) >>> 3)) = newGl := by
          rw [show (if h.bucketMask.ult 8#64 = true then h.bucketMask
              else ((h.bucketMask + 1#64) &&& 0xfffffffffffffff8#64) - ((h.bucketMask + 1#64) >>> 3)) =
              (if h.bucketMask < 8#64 then h.bucketMask
              else ((h.bucketMask + 1#64) &&& 0xfffffffffffffff8#64) - ((h.bucketMask + 1#64) >>> 3)) by
                by_cases hc : h.bucketMask < 8#64 <;> simp [hc, BitVec.ult_iff_lt]]
          rw [hMask, show buckets = 2 ^ k from hLenK]
          exact clear_growthLeft_arith hk2 hk30
        rw [hGlEq]
        prog_steps_block
        -- Reconstruct `U64MapOwn block p entries' []`
        let h' : RawMapHdr := { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := newGl, items := 0#64 }
        have hNewGlNat : newGl.toNat = fullCapacity (2 ^ k) := by
          dsimp only [newGl]
          have hfc : fullCapacity (2 ^ k) < 2 ^ k := by
            unfold fullCapacity
            split
            · omega
            · split <;> omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hCtrlEq : List.replicate oldCtrl.length Pure.TAG_EMPTY =
            mirrorCtrlBytes16 entries'.length (entries'.map Pure.BucketEntry.ctrlByte) := by
          have hmap : entries'.map Pure.BucketEntry.ctrlByte = List.replicate buckets Pure.TAG_EMPTY := by
            simp [entries', List.map_replicate, Pure.BucketEntry.ctrlByte]
          rw [hOldLen, hmap, show entries'.length = buckets by simp [entries']]
          exact (mirrorCtrlBytes16_replicate_empty (by rw [show buckets = 2 ^ k from hLenK]; exact pow2_ge_four_cases hk2)).symm
        have hE'Empty : entries'.isEmpty = false := by
          have hpos : 0 < buckets := by omega
          dsimp only [entries']
          cases hb : buckets with | zero => omega | succ n => rfl
        have hE'Len : entries'.length = buckets := List.length_replicate
        have hE'Del : entries'.countP Pure.BucketEntry.isDeleted = 0 := by
          simp [entries', Pure.BucketEntry.isDeleted]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ entries')
        refine X86.pure_sepConj_intro_left ⟨hE'Len, by omega⟩ ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h')
        refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, ?_, RefinesAssocMap_replicate_empty buckets⟩ ?_
        · dsimp only [h', entries']; rw [hNewGlNat, show buckets = 2 ^ k from hLenK]
          exact SwissTableInv16_replicate_empty hk2 hk30
        · simp only [hE'Empty, Bool.false_eq_true, ↓reduceIte, h']
          rw [← hCtrlEq, hE'Len]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
              X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
              X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 newGl) ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 0#64)) ∗
             (block allocBase req ∗ TableBucketsOwn h.ctrl entries' ∗
              X86.ptsTo h.ctrl .full (List.replicate oldCtrl.length Pure.TAG_EMPTY)))) ?_
          refine X86.sepConj_mono_right _ ?_
          exact X86.pure_sepConj_intro_left ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
