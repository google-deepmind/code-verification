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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance
import LibsignalBinary.Proofs.Spqr.ChainRecvKey

/-!
# Pooled `Chain::recv_key` Contract on `SpqrPoolEnv.mShared` (`Spqr.PoolAlloc2`)

Part of [LibsignalBinary](../../../README.md).

Proves `chain_recv_key_shared_ok`, verifying `chainRecvKeyAtom` (`Chain::recv_key`) against
`TopApiSpecs.chainRecvKeySpec` over `(env.mShared gid0 ma0 m0 paFloor saFloor)` within
`CHAIN_RECV_KEY_POOL_PHYS = 12,000,000` B and `CHAIN_RECV_KEY_POOL_SLOTS = 1,620` VMA
slots whenever `chainRecvKeySmallB ch = true` (`maxJumpOrDefault ≤ 25,000`,
`maxOooKeysOrDefault ≤ 2,000`, and `∀ l ∈ ch.links, l.recv.prev.data.length ≤ 79,236`, which holds
on every `TopStateTight` session state).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp VaGranularity
  emp pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_elim_left sepExists_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngBlock MallocngHeapPAt)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chain SpqrApiResult spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom hkdfToSliceCallSpec SpqrChainCodeCtx
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (
  recvMaxCap recvStepPhys ChainRecvKeyValid chainRecvKeyPhysCost chainRecvKeySlotsCost
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKey (recv_key_prologue_to_ac_gt)
open LibsignalBinary.Proofs.Spqr.Chain (
  ChainPlacement ChainLoadedCtx ChainExtDeps
  chainLoadedCtx_to_spqrChainCodeCtx chain_recv_key_ok
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (chainRecvKeySpec)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (SpqrPoolEnv exit_spqrSharedPool)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (mSharedSha mSharedSha_block)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS chainRecvKeyPoolSN
  chainRecvKeySmallB mem_le_chainMaxPrev2
  chainRecvKeyPoolPhys chainRecvKeyPoolSlots
  not_chain_isPanic_of_api except_post_to_api_post epochIdx_ok_bounds recv_key_gt_ac_pool
)

export LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS chainRecvKeyPoolSN chainRecvKeySmallB
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc2c (chainRecvKeyPoolPhys chainRecvKeyPoolSlots)

/-- Every `(env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa` bounds `pa ≤ MAX_MALLOC_REQ`. -/
theorem mShared_heap_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ := by
  refine Entails.trans (exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa sa) ?_
  unfold MallocngHeapPAt
  refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, _, hgib⟩ => ?_
  unfold Gib2IfacePred VaGranularity.slotBytes at hgib; dsimp only at hgib; unfold MAX_MALLOC_REQ
  exact pure_intro (by omega)

theorem mSharedSha_heap_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ :=
  Entails.trans (sepConj_elim_left _ _)
    (mShared_heap_le_max env gid0 ma0 m0 paFloor saFloor pa sa)

open LibsignalBinary.Proofs.Common.AtomSepHoareBase (keep_pure stackBelow_dup_bound)

section ChainRecvKeyPoolProof
attribute [local irreducible] spqrHkdfWith

/-- Pooled `Chain::recv_key` contract on `(mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor)` plugging
directly into `SpqrTopApiDeps.chain_recv_key_ok`. -/
theorem chain_recv_key_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {hs : Nat}
    (F : ShaCompress) (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : ChainPlacement pl) (hplRaw : SpqrRawVecPlacement pl)
    (hctx : ctx ⊢ ChainLoadedCtx pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (deps : ChainExtDeps onExit pl ctx F (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor)
      4976 hs 4880 4960 1680)
    (hhkdf_sha : ∀ (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F shaInv dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : Epoch) (idx : BitVec 32)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr selfPtr ch epoch idx
        pa sa (chainRecvKeyPoolPhys ch epoch idx) (chainRecvKeyPoolSlots ch epoch idx)
        (chainRecvKeyPoolSN hs)) := by
  let m := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
  have hm_blk : m.Block = MallocngBlock γ := mSharedSha_block env shaInv _ _ _ _ _
  by_cases hnoP_api :
      (!(SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) epoch idx)).isPanic) = true
  · have hnoP := not_chain_isPanic_of_api hnoP_api
    have hdelegate :
        ((pa ≤ MAX_MALLOC_REQ → chainRecvKeyPoolPhys ch epoch idx ≤ pa →
            ChainRecvKeyValid F ch epoch idx) ∧
          chainRecvKeyPhysCost ch epoch idx ≤ chainRecvKeyPoolPhys ch epoch idx ∧
          chainRecvKeySlotsCost ch epoch idx ≤ chainRecvKeyPoolSlots ch epoch idx) →
        AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
          (chainRecvKeySpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx
            pa sa (chainRecvKeyPoolPhys ch epoch idx) (chainRecvKeyPoolSlots ch epoch idx)
            (chainRecvKeyPoolSN hs)) := by
      rintro ⟨hval_imp, hp_le, hsl_le⟩ rb0 cap hsp0 hneed
      have hheap_max := mSharedSha_heap_le_max env shaInv gid0 ma0 m0 paFloor saFloor pa sa
      refine Reaches.mono_pre
        (keep_pure (Entails.trans (by dsimp only [chainRecvKeySpec]; sep_cancel) hheap_max))
        (Reaches.pure_left fun hpa_max => ?_)
      have hbase := chain_recv_key_ok F m sretPtr selfPtr ch epoch idx pa sa hpl hctx deps
      have hconseq : AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
          (chainRecvKeySpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx
            pa sa (chainRecvKeyPoolPhys ch epoch idx) (chainRecvKeyPoolSlots ch epoch idx)
            (chainRecvKeyPoolSN hs)) := by
        refine AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure.chainRecvKeySpec F m.Heap m.Block
            sretPtr selfPtr ch epoch idx pa sa 4976 hs 4880 4960 1680)
          (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hbase
        · dsimp only [chainRecvKeySpec, LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure.chainRecvKeySpec]
          rw [hm_blk]
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, _, _, hsret, _, _, _, _, hp, hsl⟩ => ?_
          refine pure_sepConj_intro_left
            ⟨hx0, hx1, hx2, hx3, hsret, hval_imp hpa_max hp,
              Nat.le_trans hp_le hp, Nat.le_trans hsl_le hsl⟩ (by sep_perm)
        · dsimp only [chainRecvKeySpec, LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure.chainRecvKeySpec]
          rw [hm_blk]
          exact except_post_to_api_post F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx
            pa sa (chainRecvKeyPoolPhys ch epoch idx) (chainRecvKeyPoolSlots ch epoch idx)
            (pa - chainRecvKeyPhysCost ch epoch idx) (sa - chainRecvKeySlotsCost ch epoch idx)
            hnoP_api (by omega) (by omega)
      exact hconseq rb0 cap hsp0 hneed
    have hprev_valid : ∀ (hzero_sub : ∀ eI link, ch.epochIdx epoch = .ok eI →
          ch.links[eI]? = some link → idx.toNat - link.recv.ctr.toNat = 0),
        pa ≤ MAX_MALLOC_REQ → chainRecvKeyPoolPhys ch epoch idx ≤ pa →
        ChainRecvKeyValid F ch epoch idx := by
      intro hzero_sub hpa_max hp
      refine ⟨hnoP, fun eI link heI hlk => ?_⟩
      have hz := hzero_sub eI link heI hlk
      unfold recvMaxCap; rw [hz, Nat.mul_zero, Nat.add_zero]
      by_cases hsm : chainRecvKeySmallB ch = true
      · unfold chainRecvKeySmallB at hsm
        obtain ⟨_, _, h79k⟩ := of_decide_eq_true hsm
        have hl79 := h79k link (List.mem_of_getElem? hlk)
        unfold MAX_MALLOC_REQ; change max (2 * link.recv.prev.data.length) 8 ≤ _; omega
      · have hsm_f : chainRecvKeySmallB ch = false := Bool.eq_false_iff.mpr hsm
        simp only [chainRecvKeyPoolPhys, hsm_f, Bool.false_eq_true, ↓reduceIte] at hp
        have hmem_le := mem_le_chainMaxPrev2 (List.mem_of_getElem? hlk)
        omega
    by_cases he0 : (epoch == 0#64 && idx == 0#32) = true
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he0
      rcases he0 with ⟨he_z, hi_z⟩
      refine hdelegate ⟨hprev_valid fun _ _ _ _ => by subst hi_z; simp, ?_, ?_⟩
      · subst he_z hi_z
        have hc0 : chainRecvKeyPhysCost ch 0#64 0#32 = 0 := rfl
        rw [hc0]; exact Nat.zero_le _
      · subst he_z hi_z
        have hc0 : chainRecvKeySlotsCost ch 0#64 0#32 = 0 := rfl
        rw [hc0]; exact Nat.zero_le _
    · have hne0 : (epoch == 0#64 && idx == 0#32) = false := Bool.eq_false_iff.mpr he0
      cases hepoch : ch.epochIdx epoch with
      | error err =>
        refine hdelegate ⟨fun _ _ => ⟨hnoP, fun _ _ h => by rw [hepoch] at h; cases h⟩, ?_, ?_⟩
        · simp [chainRecvKeyPhysCost, hne0, hepoch]
        · simp [chainRecvKeySlotsCost, hne0, hepoch]
      | ok epochIndex =>
        obtain ⟨_, _, _, hidx_lt⟩ := epochIdx_ok_bounds hepoch
        let targetLink := ch.links[epochIndex]'hidx_lt
        have hlink_ok : ch.links[epochIndex]? = some targetLink := List.getElem?_eq_getElem hidx_lt
        by_cases hle_ctr : idx ≤ targetLink.recv.ctr
        · have hcases_le : idx < targetLink.recv.ctr ∨ (idx == targetLink.recv.ctr) = true := by
            by_cases hlt : idx < targetLink.recv.ctr
            · exact Or.inl hlt
            · exact Or.inr (beq_iff_eq.mpr (by bv_omega))
          refine hdelegate ⟨hprev_valid fun eI link heI hlk => ?_, ?_, ?_⟩
          · rw [hepoch] at heI; cases heI; rw [hlink_ok] at hlk; cases hlk
            have := BitVec.le_def.mp hle_ctr; omega
          · have hcost32 : mallocPhysCost 32 ≤ 1200000 := by decide
            unfold chainRecvKeyPoolPhys chainRecvKeyPhysCost
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, hepoch, hlink_ok,
              CHAIN_RECV_KEY_POOL_PHYS]
            rcases hcases_le with hlt | heq
            · simp only [hlt, ↓reduceIte]; split_ifs <;> omega
            · have hlt_f : ¬ (idx < targetLink.recv.ctr) := by
                have := beq_iff_eq.mp heq; bv_omega
              simp only [hlt_f, ↓reduceIte, heq]; split_ifs <;> omega
          · have hsl32 : mallocSlotsCost 32 = 32 := by decide
            unfold chainRecvKeyPoolSlots chainRecvKeySlotsCost
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, hepoch, hlink_ok,
              CHAIN_RECV_KEY_POOL_SLOTS]
            rcases hcases_le with hlt | heq
            · simp only [hlt, ↓reduceIte]; split_ifs <;> omega
            · have hlt_f : ¬ (idx < targetLink.recv.ctr) := by
                have := beq_iff_eq.mp heq; bv_omega
              simp only [hlt_f, ↓reduceIte, heq]; split_ifs <;> omega
        · have hgt_ctr : targetLink.recv.ctr < idx := by bv_omega
          by_cases hfb :
              chainRecvKeySmallB ch = false ∧
                ¬ (idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault)
          · rcases hfb with ⟨hsm_f, hnj⟩
            refine hdelegate ⟨fun hpa_max hp => ⟨hnoP, fun eI link heI hlk => ?_⟩, ?_, ?_⟩
            · rw [hepoch] at heI; cases heI; rw [hlink_ok] at hlk; cases hlk
              have hlt_f : ¬ (idx < targetLink.recv.ctr) := by bv_omega
              have heq_f : (idx == targetLink.recv.ctr) = false :=
                beq_false_of_ne (by intro h; rw [h] at hgt_ctr; exact BitVec.lt_irrefl _ hgt_ctr)
              have hcostP : chainRecvKeyPhysCost ch epoch idx =
                  (idx.toNat - targetLink.recv.ctr.toNat) *
                    recvStepPhys (recvMaxCap targetLink idx) +
                  mallocPhysCost 35 + mallocPhysCost 32 := by
                simp [chainRecvKeyPhysCost, hne0, hepoch, hlink_ok, hlt_f, heq_f, hnj]
              simp only [chainRecvKeyPoolPhys, hsm_f, Bool.false_eq_true, ↓reduceIte, hcostP] at hp
              have hpos : 1 ≤ idx.toNat - targetLink.recv.ctr.toNat := by
                have := BitVec.lt_def.mp hgt_ctr; omega
              have hcap_le_step : recvMaxCap targetLink idx ≤
                  recvStepPhys (recvMaxCap targetLink idx) := by
                unfold recvStepPhys; omega
              have hmul_ge := Nat.mul_le_mul_right (recvStepPhys (recvMaxCap targetLink idx)) hpos
              omega
            · simp [chainRecvKeyPoolPhys, hsm_f]
            · simp [chainRecvKeyPoolSlots, hsm_f]
          · have hcase : idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault ∨
                chainRecvKeySmallB ch = true := by
              by_cases hj : idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault
              · exact Or.inl hj
              · refine Or.inr ?_
                cases hsm : chainRecvKeySmallB ch with
                | true => rfl
                | false => exact False.elim (hfb ⟨hsm, hj⟩)
            have hctxCh : ctx ⊢ SpqrChainCodeCtx pl :=
              Entails.trans hctx (chainLoadedCtx_to_spqrChainCodeCtx pl)
            have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
              Entails.trans hctxCh (by unfold SpqrChainCodeCtx; sep_cancel)
            apply AbiCallOk.of_exact_stack; intro rb0 hsp0
            dsimp only [chainRecvKeySpec]; rw [← hm_blk]
            sym_open_inv as
              ⟨hx0, hx1, hx2, hx3_tr, _, _, hsret_bnd, _, _, _, _, hp_need, hs_need⟩
            sep_rw [stackBelow_dup_bound rb0.sp (chainRecvKeyPoolSN hs)]
            sym_open_inv as ⟨hsp_ge⟩
            refine Reaches.mono_pre (by dsimp only [m]; sep_perm)
              (recv_key_prologue_to_ac_gt (m := m) hcode sretPtr selfPtr ch epoch idx epochIndex targetLink
                pa sa (chainRecvKeyPoolSN hs) rb0 _ hsp0 hsp_ge
                (by unfold chainRecvKeyPoolSN; omega) hx0 hx1 hx2 hx3_tr hsret_bnd
                hne0 hepoch hlink_ok hgt_ctr ?_)
            intro cLink rbac hsret hself hch hep hidx heI hlk hrb0 hsp9 hx29_9 hx1_9 hx8_9
              hx10_9 hx19_9 hx20_9 hx21_9 hx22_9 hcs9
            have hgt_call := recv_key_gt_ac_pool F env shaInv gid0 ma0 m0 paFloor saFloor
              hpl hplRaw hctxCh hraw hcode hcode_cat
              hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hmemcpy deps hhkdf_sha
              cLink rbac pa sa (by rw [hidx, hlk]; exact hgt_ctr)
              (by rw [hch, hep, hidx]; exact hnoP_api)
              (by rw [hch, hep, hidx]; exact hp_need)
              (by rw [hch, hep, hidx]; exact hs_need)
              (by rw [hch, hidx, hlk]; exact hcase)
              (by rw [hrb0]; exact hsp9) (by rw [hrb0]; exact hx29_9)
              (by rw [hself]; exact hx1_9) (by rw [hlk]; exact hx8_9)
              (by rw [hch]; exact hx10_9) (by rw [hsret]; exact hx19_9)
              (by rw [hidx]; exact hx20_9) hx21_9 hx22_9 (by rw [hrb0]; exact hcs9)
            rw [hsret, hself, hch, hep, hidx, hlk, hrb0] at hgt_call
            exact Reaches.mono_pre (by dsimp only [m]; sep_perm) hgt_call
  · apply AbiCallOk.of_exact_stack; intro rb0 _
    dsimp only [chainRecvKeySpec]
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (Reaches.pure_left False.elim)
    refine Entails.trans (by sep_cancel : _ ⊢
      ⌜rb0.x0 = sretPtr ∧ rb0.x1 = selfPtr ∧ rb0.x2 = epoch ∧ BitVec.truncate 32 rb0.x3 = idx ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
        selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        (!(SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) epoch idx)).isPanic) = true ∧
        chainRecvKeyPoolPhys ch epoch idx ≤ pa ∧ chainRecvKeyPoolSlots ch epoch idx ≤ sa⌝ ∗ emp) ?_
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left (False.elim (hnoP_api h.2.2.2.2.2.2.2.2.2.2.1)) Entails.rfl

end ChainRecvKeyPoolProof

end LibsignalBinary.Proofs.Spqr.PoolAlloc2
