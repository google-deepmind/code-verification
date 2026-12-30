/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Protocol.DropGlue
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Store-Session Tail (ProofLib V5, `Cli.HandshakeDecryptPrekey3b`)

Proves `mdp_store_session_b54` (`b54 -> b55 -> b57..b61 -> b62..b68/b72/b73/b99 -> b574` on `Ok`,
or `-> b71 -> b79` via `mdp_store_err_free_pt_b79` on `Err`) in ProofLib V5 (`mdpWpBlock`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepImp_intro ptsTo_append)
open AsmCore (word32OfBytesLE word128OfBytesLE leBytes32)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open LibsignalBinary.Generated.Cli (cst8Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  storeSessionFutVtAtom storeSessionPollAtom DynFutureVtableLoaded dirUpsert
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  storeSessionSpec boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  storeSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_toNat reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  leBytes128_word128_exact split_ptsTo_word128 relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  boxedFut32Ptr3_to_raw vt_slot_store_session
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps
  mdpRegsOfGprs mdpRegsOfSret ab0_bound mdp_envs_rhs mdp_wp_abi_0 mdp_wp_abi_1
  mdp_wp_ind_2 mdp_wp_ind_sret mdp_wpBlock_elimBupd_of_pures_load
  split_ptsTo_word32 forget_ptsTo_len u_reclaim8 u_merge sepImp_mp_swap
  mdp_blk574_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  neg3_add3_ne_zero neg2_add2_ne_zero split_vec24_4_16_4
  MdpFutDropSite mdp_fut_drop_v5 mdp_store_err_free_pt_b79
)

private def HeldCtx (P : SepProp) : SepProp := P

local instance instMdpElimBupdBlk57 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 57 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 720#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk67 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 67 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 18446744073709551608#64, []), (.bin .add .w64, [4, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk72 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 72 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 224#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk574 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 574 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 352#64, []), (.bin .add .w64, [3, 0])] .w128 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk574 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 574 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 352#64, []), (.bin .add .w64, [3, 0])] .w128 0 _ (by rfl) (by rfl)

private theorem ofNat64_ne_zero {n : Nat} (hn : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h; rw [ofNat64_toNat hlt] at this; exact hn this

private theorem neg1_add1_ne_zero_iff {w : BitVec 64} (h : w ≠ vecNoneNicheWord) :
    w + 1#64 ≠ 0#64 := by
  intro h0; apply h; dsimp only [vecNoneNicheWord]; bv_solve

private theorem vecBack_of_full {block : BitVec 64 → Nat → SepProp} {eCap : Nat}
    {eBuf : BitVec 64} {v : List (BitVec 8)} :
    (if eCap = 0 then emp
     else ptsTo eBuf .full v ∗
       (if Dfrac.full = .full then ptsToUninit (eBuf + BitVec.ofNat 64 v.length) (eCap - v.length) ∗ block eBuf eCap
        else emp)) =
    (if eCap = 0 then emp
     else ptsTo eBuf .full v ∗ ptsToUninit (eBuf + BitVec.ofNat 64 v.length) (eCap - v.length) ∗ block eBuf eCap) := by
  by_cases h : eCap = 0 <;> simp [h]

private theorem reclaim_vec_backing {eBuf : BitVec 64} {v : List (BitVec 8)} {eCap : Nat}
    (hle : v.length ≤ eCap) :
    (ptsTo eBuf .full v ∗ ptsToUninit (eBuf + BitVec.ofNat 64 v.length) (eCap - v.length)) ⊢
      |==> ptsToUninit eBuf eCap := by
  ipm enter as [hv, hr]
  ipm update hu consuming [hv] by forget_ptsTo_len eBuf v v.length rfl
  ipm have hall consuming [hu, hr] by
    u_merge (m := v.length) (n := eCap - v.length) (k := eCap) (by omega) rfl
  ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

/-- Inner drop loop (`b67 -> b68? -> b66 -> b67 | b72`) over a non-empty slice of `RustVecU8Own`. -/
private theorem mdp_drop_prev_slice_b67 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (futPtr pollSretPtr x27 buf0 w22 : BitVec 64) (pa sa : Nat) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (p : BitVec 64),
      rest.length + 1 < 2 ^ 60 →
      (RustVecU8SliceOwn m.Block p .full (v :: rest) ∗ m.Heap pa sa ∗
        ((ptsToUninit p (24 * (rest.length + 1)) ∗ m.Heap pa sa) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 72
            [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 x27,
             .int .w64 buf0, .int .w64 w22])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 67
        [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 x27,
         .int .w64 (p + 8#64), .int .w64 buf0, .int .w64 w22,
         .int .w64 (BitVec.ofNat 64 (rest.length + 1))] := by
  intro rest
  induction rest with
  | nil =>
    intro v p _
    ipm enter as [hsl, hheap, hcont]
    dsimp only [RustVecU8SliceOwn] at *
    ipm have [hv1, _hemp] from hyp hsl
    dsimp only [RustVecU8Own] at *
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hv1
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    have hsub8 : (p + 8#64) + 18446744073709551608#64 = p := by bv_omega
    ipm have hcap' consuming [hcap] by
      Entails.of_eq (by rw [hsub8] : ptsToU64 p .full _ = ptsToU64 ((p + 8#64) + 18446744073709551608#64) .full _)
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by
        Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      mdp_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      mdp_exec 1, 5, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by
        Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
  | cons v2 rest2 ih =>
    intro v p hlt
    ipm enter as [hsl, hheap, hcont]
    ipm have [hv1, hrest] consuming [hsl] by
      Entails.of_eq (rfl : RustVecU8SliceOwn m.Block p .full (v :: v2 :: rest2) =
        (RustVecU8Own m.Block p .full v ∗ RustVecU8SliceOwn m.Block (p + 24#64) .full (v2 :: rest2)))
    dsimp only [RustVecU8Own]
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hv1
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    have hsub8 : (p + 8#64) + 18446744073709551608#64 = p := by bv_omega
    ipm have hcap' consuming [hcap] by
      Entails.of_eq (by rw [hsub8] : ptsToU64 p .full _ = ptsToU64 ((p + 8#64) + 18446744073709551608#64) .full _)
    have hcnt : BitVec.ofNat 64 ((v2 :: rest2).length + 1) - 1#64 = BitVec.ofNat 64 (rest2.length + 1) :=
      ofNat64_sub_one (n := rest2.length + 2) (by omega) (by simp at hlt; omega)
    have hcntNz : BitVec.ofNat 64 (rest2.length + 1) ≠ 0#64 :=
      ofNat64_ne_zero (by omega) (by simp at hlt; omega)
    have hp24 : p + 32#64 = (p + 24#64) + 8#64 := by bv_omega
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      rw [hcnt, beq_eq_false_iff_ne.mpr hcntNz, hp24]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by
        Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (p + 24#64) (by simp at hlt ⊢; omega)
      ipm goal split left [hrest]; · ipm goal exact hrest
      ipm goal split left [hheap]; · ipm goal exact hheap
      ipm intro hdone
      ipm have [hurest, hheap'] from hyp hdone
      ipm have huall consuming [hu24, hurest] by
        u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * (rest2.length + 1 + 1)) (by omega) rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      mdp_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      mdp_exec 1, 5, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      rw [hcnt, beq_eq_false_iff_ne.mpr hcntNz, hp24]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by
        Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (p + 24#64) (by simp at hlt ⊢; omega)
      ipm goal split left [hrest]; · ipm goal exact hrest
      ipm goal split left [hheap']; · ipm goal exact hheap'
      ipm intro hdone
      ipm have [hurest, hheap2] from hyp hdone
      ipm have huall consuming [hu24, hurest] by
        u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * (rest2.length + 1 + 1)) (by omega) rfl
      ipm goal apply hyp hcont; ipm frame

private theorem vec24_tail16_pack_36 (p : BitVec 64) {vecBs24 tail16 : List (BitVec 8)}
    (h24 : vecBs24.length = 24) (h16 : tail16.length = 16) :
    (ptsToU128 p .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
     ptsToU32 (p + 16#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
     ptsTo (p + 20#64) .full tail16) =
    ptsTo p .full ((vecBs24 ++ tail16).drop 4) := by
  have ht40 : (vecBs24 ++ tail16).length = 40 := by simp [h24, h16]
  have hd4 : (vecBs24 ++ tail16).drop 4 = vecBs24.drop 4 ++ tail16 := by
    rw [List.drop_append_of_le_length (by omega)]
  have hw4 : ptsTo p .full (vecBs24.drop 4) =
      (ptsToU128 p .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
       ptsToU32 (p + 16#64) .full (word32OfBytesLE (vecBs24.drop 20) 0)) := by
    rw [split_ptsTo_word128 p (n := 4) (by simp [h24]),
        split_ptsTo_word32 (p + 16#64) (n := 0) (by simp [h24])]
    have hnil : List.drop 4 (List.drop 16 (List.drop 4 vecBs24)) = [] := by simp [h24]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd]
  rw [hd4, ptsTo_append (addr := p) (by simp [h24, h16]), hw4,
      show (vecBs24.drop 4).length = 20 by simp [h24], sepConj_assoc]

private theorem vec24_word0_eq {vecBs24 tail16 : List (BitVec 8)} (h24 : vecBs24.length = 24) :
    word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ tail16) 0 := by
  have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have e2 : leBytes32 (word32OfBytesLE (vecBs24 ++ tail16) 0) = (vecBs24 ++ tail16).take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp; omega), List.drop_zero]
  have et : vecBs24.take 4 = (vecBs24 ++ tail16).take 4 := by
    rw [List.take_append_of_le_length (by omega)]
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))

set_option maxHeartbeats 1200000 in
/-- Stage B `store_session` future + `SessionRecord` drop + `Poll::Ready` exit (`b54 -> retPost`). -/
theorem mdp_store_session_b54 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {prev : List (List (BitVec 8))} {sd'' : ProtoSessionData} {pt : List (BitVec 8)}
    (ha : MdpArgsValid a)
    (hrn_len : rName.length ≤ 8180)
    (hch_cap : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded prev (some sd''))
    (hpa : mallocPhysCost 32 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.sessPollSlots ≤ sa) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
     RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
     ptsToUninit (ab 0 + 0x350#64) 36 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
     DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
     m.Heap pa sa ∗
     (match sops.sessEnc prev (some sd'') with
      | none =>
        ∀ₛ (pa' sa' : Nat) (tail40 : List (BitVec 8)),
          (⌜pa - mallocPhysCost 32 - sops.sessPollPhys ≤ pa' ∧
            sa - mallocSlotsCost 32 - sops.sessPollSlots ≤ sa' ∧
            tail40.length = 40⌝ ∗
           ctx ∗
           MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
           PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
           ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
           ptsToUninit (a.futPtr + 0x280#64) 24 ∗
           ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
           ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
           ptsToUninit (ab 0 + 0x350#64) 36 ∗
           ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
           ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
           CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
           DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
           m.Heap pa' sa') -∗ retPost []
      | some serBs =>
        ∀ₛ (pa' sa' : Nat) (tail40 : List (BitVec 8)),
          (⌜pa - mallocPhysCost 32 - sops.sessPollPhys ≤ pa' ∧
            sa - mallocSlotsCost 32 - sops.sessPollSlots ≤ sa' ∧
            tail40.length = 40⌝ ∗
           ctx ∗
           MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
           PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
           ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
           ptsToUninit (a.futPtr + 0x280#64) 24 ∗
           ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
           ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
           ptsToUninit (ab 0 + 0x350#64) 36 ∗
           ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
           ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
           CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
           DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
             (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
           m.Heap pa' sa') -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 54
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 a.cxPtr] := by
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by decide)
  have hheld_in : ctx ⊢ HeldCtx ctx := Entails.rfl
  have hheld_out : HeldCtx ctx ⊢ ctx := Entails.rfl
  have hheld_store_vt :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ (vt_slot_store_session E.hctx))
  change HeldCtx ctx ⊢ HeldCtx ctx ∗ _ at hheld_store_vt
  have hheld_poll_vt : HeldCtx ctx ⊢
      HeldCtx ctx ∗ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded
        (pl.atomAddr storeSessionPollAtom.id) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans E.hs.vt_store_session
        (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
  ipm enter as [hctx, hsret, hargs, hrec, hpt, hst, hu2c8, hu350, hu380, hu3f0, hrem, hsess, hheap, hcont]
  ipm have hheld consuming [hctx] by hheld_in
  ipm have [hheld, hvt_store] consuming [hheld] by hheld_store_vt
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] consuming [hargs] by
    (by dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
      MdpArgsBlock pl (a.futPtr + 0x70#64) a ⊢ _)
  ipm have [hu2c8_8, hu2d0_8] consuming [hu2c8] by
    Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16).symm
  -- Step b54 up to callInd store_session
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind 8, 3, 2, (E.hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa),
    storeSessionSpec, [hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, by bv_solve, by omega, by omega⟩
    · ipm frame
  ipm intro pure futS; ipm intro pure vtS; ipm intro hst_call
  ipm have [pure hvtS_eq, hfutS, hheap1] from hyp hst_call
  subst hvtS_eq
  mdp_step_ops
  ipm ctx rename H1 to h712_futS
  ipm ctx rename H to h720_vtS
  -- Repack MdpArgsBlock; unpack CliAddressOwn -> CliAddressRef + pad7R; project poll fn ptr
  have hargs_pack :
      (ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
       ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
       ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
       ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
       ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0x98#64) .full a.identityStorePtr ∗
       ptsToU64 (a.futPtr + 0xa0#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
       ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr ExtDepsStoresLayout.preKeyStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
       ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr ExtDepsStoresLayout.signedPreKeyStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
       ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr ExtDepsStoresLayout.kyberPreKeyStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) ⊢ MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
    dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  ipm have hargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by hargs_pack
  ipm have ⟨pure pad7R, pure hr_p, hr_vec, hr_dev, hr_pad⟩ consuming [hrem] by
    (by dsimp only [CliAddressOwn]; exact Entails.rfl : CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ⊢ _)
  rcases hr_p with ⟨hrem32, hl7R⟩
  have href_pack :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗ ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; exact pure_sepConj_intro_left hrem32 Entails.rfl
  ipm have haddr_ref consuming [hr_vec, hr_dev] by href_pack
  ipm have [hheld, hvt_poll] consuming [hheld] by hheld_poll_vt
  -- Step b55 up to callInd store_session poll
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind_sret 1, 2,
    (E.hs.poll_store_session_ok (ab 0 + 0x3f0#64) futS a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64)
      dqR .full chSess rName rDev prev (some sd'') (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
    storeSessionPollSpec, [hu3f0, hfutS, hsess, haddr_ref, hrec, hheap1] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, h3f0_al, h3f0_48, hrn_len, hch_cap, hser_bnd, by omega, by omega⟩
    · ipm frame
  cases hser : sops.sessEnc prev (some sd'') with
  | none =>
    dsimp only
    ipm intro hpoll_post
    ipm have ⟨pure pa2, pure sa2, pure hp2_p, hpoll_pair, hfutS1, haddr_ref1, hrec1, hheap2⟩ from hyp hpoll_post
    ipm have [hpoll_res, hsess1] consuming [hpoll_pair] by
      (Entails.rfl : (PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) false ∗ _) ⊢ _)
    rcases hp2_p with ⟨hpa2, hsa2⟩
    -- Repack CliAddressOwn
    ipm have [pure _href_p, hr_vec1, hr_dev1] consuming [haddr_ref1] by
      (by unfold CliAddressRef; exact Entails.rfl : CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ⊢ _)
    have hrem_pack :
        (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
         ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
         ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
      dsimp only [CliAddressOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7R)
      exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
    ipm have hrem1 consuming [hr_vec1, hr_dev1, hr_pad] by hrem_pack
    have hspe_ent : PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) false ⊢
        ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)),
          ⌜(w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64)) ∧ tail40.length = 40⌝ ∗
          ptsToU64 (ab 0 + 0x3f0#64) .full w0 ∗ ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full tail40 ∗
          ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
            PollReadyVecResultOwn m.Block a.pollSretPtr none) := by
      dsimp only [PollReadyUnitResultOwn, PollReadyVecResultOwn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact relocHead_speAny m.Block (ab 0 + 0x3f0#64) a.pollSretPtr hsret48
    ipm have hspe_rel consuming [hpoll_res] by hspe_ent
    ipm have ⟨pure w0, pure tail40, pure hw0_p, h3f0_w0, h3f8_40, hspe_wand⟩ from hyp hspe_rel
    rcases hw0_p with ⟨⟨hw0_ne2, hw0_ne3⟩, ht40⟩
    ipm have h3f8_40 consuming [h3f8_40] by
      Entails.of_eq (by rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_solve] :
        ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full tail40 = ptsTo (ab 0 + 0x3f8#64) .full tail40)
    -- Finish b55 -> b57 (w0 + 3 != 0)
    mdp_step_ops
    have hne3 : (!(w0 + 3#64 == 0#64)) = true := by
      simp [beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero hw0_ne3)]
    rw [hne3]; simp only [↓reduceIte]
    -- At b57 (ElimBupd): convert BoxedFuture32Ptr3Own -> BoxedFutRawOwn
    ipm update hfutS_raw consuming [hfutS1] by
      boxedFut32Ptr3_to_raw m.Block futS a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8
    ipm have hctx consuming [hheld] by hheld_out
    ipm goal apply by mdp_fut_drop_v5 .storeSess E ab retPost tailPost a (pa := pa2) (sa := sa2)
      (futPtr := futS) (w23 := w0) (tail40 := tail40) ht40
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [h712_futS]; · ipm goal exact h712_futS
    ipm goal split left [h720_vtS]; · ipm goal exact h720_vtS
    ipm goal split left [hfutS_raw]; · ipm goal exact hfutS_raw
    ipm goal split left [hu350]; · ipm goal exact hu350
    ipm goal split left [h3f0_w0]; · ipm goal exact h3f0_w0
    ipm goal split left [h3f8_40]; · ipm goal exact h3f8_40
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro hdropS
    ipm have [hctx2, hu2c8_2, h350_36, hu3f0_2, hheap3] from hyp hdropS
    ipm have hheld_e consuming [hctx2] by hheld_in
    -- Step b61 -> b71 -> b79 (w0 + 2 != 0)
    v5_ipm_do prog_steps_block
    have hne2 : (!(w0 + 2#64 == 0#64)) = true := by
      simp [beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero hw0_ne2)]
    rw [hne2]; simp only [↓reduceIte]
    v5_ipm_do prog_steps_block
    -- At b79: call 3b1.mdp_store_err_free_pt_b79
    ipm have h350_36 consuming [h350_36] by
      (Entails.rfl : ptsTo (ab 0 + MdpFutDropSite.storeSess.dstOff) .full (tail40.drop 4) ⊢
        ptsTo (ab 0 + 0x350#64) .full (tail40.drop 4))
    ipm goal apply by mdp_store_err_free_pt_b79 E ab retPost tailPost a (pa := pa2) (sa := sa2)
      (errScratchPtr := ab 0 + 0x350#64) (w22 := (word32OfBytesLE tail40 0).zeroExtend 64) (w0 := w0)
      (pt := pt) (tail40 := tail40) (prev := prev) (curr := some sd'') ht40 (by bv_solve)
    ipm goal split left [hrec1]; · ipm goal exact hrec1
    ipm goal split left [hpt]; · ipm goal exact hpt
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [h350_36]; · ipm goal exact h350_36
    ipm goal split left [hu380]; · ipm goal exact hu380
    ipm goal split left [hheap3]; · ipm goal exact hheap3
    ipm intro herr_post
    ipm have [hrec_u, hpt_u, hs0, hs8, hst1, hu350_2, h380_36, hheap4] from hyp herr_post
    ipm have hs0_8 consuming [hs0, hs8] by
      (Entails.rfl : (ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) ⊢ _)
    ipm have hsret_err consuming [hs0_8, hspe_wand] by sepImp_mp_swap _ _
    ipm have hctx_e consuming [hheld_e] by hheld_out
    ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa2
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ tail40
    ipm goal apply hyp hk3
    ipm goal split left []
    · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
    · ipm frame
  | some serBs =>
    dsimp only
    ipm intro hpoll_post
    ipm have ⟨pure pa2, pure sa2, pure hp2_p, hpoll_pair, hfutS1, haddr_ref1, hrec1, hheap2⟩ from hyp hpoll_post
    ipm have [hpoll_res, hsess1] consuming [hpoll_pair] by
      (Entails.rfl : (PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) true ∗ _) ⊢ _)
    rcases hp2_p with ⟨hpa2, hsa2⟩
    -- Repack CliAddressOwn
    ipm have [pure _href_p, hr_vec1, hr_dev1] consuming [haddr_ref1] by
      (by unfold CliAddressRef; exact Entails.rfl : CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ⊢ _)
    have hrem_pack :
        (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
         ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
         ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
      dsimp only [CliAddressOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7R)
      exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
    ipm have hrem1 consuming [hr_vec1, hr_dev1, hr_pad] by hrem_pack
    have hunit_ent : PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) true ⊢
        ∃ₛ tail40 : List (BitVec 8), ⌜(ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
          ptsToU64 (ab 0 + 0x3f0#64) .full (-2#64) ∗ ptsTo (ab 0 + 0x3f8#64) .full tail40 := by
      dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte, resultOkNeg2Word,
        show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_solve]
      exact Entails.rfl
    ipm have ⟨pure tail40_s, pure hunit_p, h3f0_w0, h3f8_40⟩ consuming [hpoll_res] by hunit_ent
    rcases hunit_p with ⟨_, ht40_s⟩
    -- Finish b55 -> b57 (-2 + 3 != 0)
    mdp_step_ops
    simp only [show (!(-2#64 + 3#64 == 0#64)) = true by decide, ↓reduceIte]
    -- At b57 (ElimBupd): convert BoxedFuture32Ptr3Own -> BoxedFutRawOwn
    ipm update hfutS_raw consuming [hfutS1] by
      boxedFut32Ptr3_to_raw m.Block futS a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8
    ipm have hctx consuming [hheld] by hheld_out
    ipm goal apply by mdp_fut_drop_v5 .storeSess E ab retPost tailPost a (pa := pa2) (sa := sa2)
      (futPtr := futS) (w23 := -2#64) (tail40 := tail40_s) ht40_s
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [h712_futS]; · ipm goal exact h712_futS
    ipm goal split left [h720_vtS]; · ipm goal exact h720_vtS
    ipm goal split left [hfutS_raw]; · ipm goal exact hfutS_raw
    ipm goal split left [hu350]; · ipm goal exact hu350
    ipm goal split left [h3f0_w0]; · ipm goal exact h3f0_w0
    ipm goal split left [h3f8_40]; · ipm goal exact h3f8_40
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro hdropS
    ipm have [hctx2, hu2c8_2, h350_36, hu3f0_2, hheap3] from hyp hdropS
    ipm have hheld_s consuming [hctx2] by hheld_in
    -- Step b61 -> b62 (-2 + 2 == 0)
    v5_ipm_do prog_steps_block
    simp only [show (!(-2#64 + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- At b62: unpack SessionRecordRawOwn and peek ssCap at futPtr + 0xf8; relocate pt at futPtr + 0x280 -> pollSretPtr + 8
    dsimp only [SessionRecordRawOwn] at *
    ipm have ⟨pure _hrecBnd, hprev, hcurr⟩ from hyp hrec1
    have hf248 : (a.futPtr + 0xe0#64) + 24#64 = a.futPtr + 248#64 := by bv_omega
    ipm have hcurr consuming [hcurr] by
      Entails.of_eq (by rw [hf248] :
        SessionStructureOwn m.Block ((a.futPtr + 0xe0#64) + 24#64) .full sd'' =
        SessionStructureOwn m.Block (a.futPtr + 248#64) .full sd'')
    ipm have hss_peek consuming [hcurr] by sessionStructure_peek_cap (a.futPtr + 248#64) sd''
    ipm have ⟨pure ssCap, pure hssR, pure hss_lt, hss_cap, hss_rest, hss_wand⟩ from hyp hss_peek
    ipm have hpt_rel consuming [hpt] by reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64)
    ipm have ⟨pure vecBs24, pure hvec24, hpt_24, hpt_wand⟩ from hyp hpt_rel
    ipm have [hpt_w0, hpt_q4, hpt_w20] consuming [hpt_24] by
      Entails.of_eq (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24)
    have h640_eq : a.futPtr + 0x280#64 = a.futPtr + 248#64 + 392#64 := by bv_solve
    have h644_eq : a.futPtr + 0x280#64 + 4#64 = a.futPtr + 248#64 + 396#64 := by bv_solve
    have h660_eq : a.futPtr + 0x280#64 + 20#64 = a.futPtr + 248#64 + 412#64 := by bv_solve
    ipm have hpt_w0 consuming [hpt_w0] by
      Entails.of_eq (by rw [h640_eq] : ptsToU32 (a.futPtr + 0x280#64) .full _ = ptsToU32 (a.futPtr + 248#64 + 392#64) .full _)
    ipm have hpt_q4 consuming [hpt_q4] by
      Entails.of_eq (by rw [h644_eq] : ptsToU128 (a.futPtr + 0x280#64 + 4#64) .full _ = ptsToU128 (a.futPtr + 248#64 + 396#64) .full _)
    ipm have hpt_w20 consuming [hpt_w20] by
      Entails.of_eq (by rw [h660_eq] : ptsToU32 (a.futPtr + 0x280#64 + 20#64) .full _ = ptsToU32 (a.futPtr + 248#64 + 412#64) .full _)
    -- Split ab 0 + 0x380 (36B) into 16 + 4 + 16
    ipm have [hu380_16, hu390_20] consuming [hu380] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x380 16 20 0x390 36).symm
    ipm have [hu390_4, hu394_16] consuming [hu390_20] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x390 4 16 0x394 20).symm
    -- Step b62 -> b63 (ssCap + 1 != 0)
    v5_ipm_do prog_steps_block
    rw [ofNat64_add_one_ne_zero hss_lt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm ctx rename H1 to h390_w20
    ipm ctx rename H to h380_q4
    -- Restore SessionStructureOwn and enter b63 -> call dropGlueSS
    ipm have hss_pair consuming [hss_cap, hss_rest] by
      (Entails.rfl : (ptsToU64 (a.futPtr + 248#64) .full (BitVec.ofNat 64 ssCap) ∗ hssR) ⊢ _)
    ipm have hss consuming [hss_pair, hss_wand] by sepImp_mp_swap _ _
    v5_ipm_do prog_enter
    mdp_step_ops
    -- Reclaim ab 0 + 0x350 (36B) and a.futPtr + 0x280 (24B) right at Op.call 2 (absorbs |==>!)
    ipm have h350_36 consuming [h350_36] by
      (Entails.rfl : ptsTo (ab 0 + MdpFutDropSite.storeSess.dstOff) .full (tail40_s.drop 4) ⊢
        ptsTo (ab 0 + 0x350#64) .full (tail40_s.drop 4))
    ipm update hu350_2 consuming [h350_36] by forget_ptsTo_len (ab 0 + 0x350#64) (tail40_s.drop 4) 36 (by simp [ht40_s])
    ipm update hu280_4a consuming [hpt_w0] by u_reclaim4 _ _
    ipm update hu280_16 consuming [hpt_q4] by u_reclaim16 _ _
    ipm update hu280_4b consuming [hpt_w20] by u_reclaim4 _ _
    ipm have hu280_24 consuming [hu280_4a, hu280_16, hu280_4b] by
      Entails.of_eq (by
        rw [← h640_eq, ← h644_eq, ← h660_eq, ← sepConj_assoc]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [uninit_merge_off a.futPtr 0x280 4 16 0x284 20,
            uninit_merge_off a.futPtr 0x280 20 4 0x294 24] :
        (ptsToUninit (a.futPtr + 248#64 + 392#64) 4 ∗
         ptsToUninit (a.futPtr + 248#64 + 396#64) 16 ∗
         ptsToUninit (a.futPtr + 248#64 + 412#64) 4) = ptsToUninit (a.futPtr + 0x280#64) 24)
    mdp_exec 2, 9, 1, 1, (E.dropGlueSSOk (a.futPtr + 248#64) sd'' pa2 sa2),
      dropGlueSessionStructureSpec, [hss, hheap3] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0; ipm intro hdropSS_post
    ipm have [huc344, hheap4] from hyp hdropSS_post
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    -- Now at b64: drop RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev -> b72 -> (b99|b73) -> b574!
    let w22v : BitVec 64 := (word32OfBytesLE vecBs24 0).zeroExtend 64
    dsimp only [RustVecVecU8Own] at *
    ipm have ⟨pure cap, pure bufPtr, pure hp, hcap, hbuf, hlenw, hback⟩ from hyp hprev
    rcases hp with ⟨_, hle, hc63, hc24, hne, _, _⟩
    have h232 : (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 232#64 := by bv_omega
    have h240 : (a.futPtr + 0xe0#64) + 16#64 = (a.futPtr + 232#64) + 8#64 := by bv_omega
    ipm have hbuf consuming [hbuf] by
      Entails.of_eq (by rw [h232] : ptsToU64 ((a.futPtr + 0xe0#64) + 8#64) .full bufPtr = ptsToU64 (a.futPtr + 232#64) .full bufPtr)
    ipm have hlenw consuming [hlenw] by
      Entails.of_eq (by rw [h240] : ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) = ptsToU64 ((a.futPtr + 232#64) + 8#64) .full (BitVec.ofNat 64 prev.length))
    have h574_finish :
        (ptsToU64 (a.futPtr + 224#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (a.futPtr + 232#64) .full bufPtr ∗
         ptsToU64 ((a.futPtr + 232#64) + 8#64) .full (BitVec.ofNat 64 prev.length) ∗
         ptsToUninit (a.futPtr + 248#64) 344 ∗
         ptsToUninit (a.futPtr + 0x280#64) 24 ∗
         ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToU128 (ab 0 + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
         ptsToU32 (ab 0 + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
         ptsToUninit (ab 0 + 0x394#64) 16 ∗
         (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
         m.Heap pa2 sa2 ∗
         ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
           ptsToUninit (a.futPtr + 0x280#64) 24 ∗
           PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
           ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
           (∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4)) ∗
           m.Heap pa2 sa2) -∗ retPost [])) ⊢
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 574
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 544#64),
           .int .w64 w22v, .int .w64 (-2#64)] := by
      ipm enter as [hc, hb, hl, huc, hu280, hsr, hst', hq4, hw20, hu16, hptw, hh, hret]
      ipm update hu0 consuming [hc] by u_reclaim8 _ _
      ipm update hu1 consuming [hb] by u_reclaim8 _ _
      ipm update hu2 consuming [hl] by u_reclaim8 _ _
      ipm have hu01 consuming [hu0, hu1] by
        u_merge (p := a.futPtr + 224#64) (q := a.futPtr + 232#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
      ipm have hu24 consuming [hu01, hu2] by
        u_merge (p := a.futPtr + 224#64) (q := (a.futPtr + 232#64) + 8#64) (m := 16) (n := 8) (k := 24) rfl (by bv_omega)
      ipm have hu368 consuming [hu24, huc] by
        u_merge (p := a.futPtr + 224#64) (q := a.futPtr + 248#64) (m := 24) (n := 344) (k := 368) rfl (by bv_omega)
      ipm goal apply by mdp_materialize_post (ab 0 + 0x394#64) 16
      ipm goal split left [hu16]; · ipm goal exact hu16
      ipm intro pure tail16; ipm intro pure ht16; ipm intro ht16_pts
      let tail40 := vecBs24 ++ tail16
      have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
      have hpack36 :
          (ptsToU128 (ab 0 + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
           ptsToU32 (ab 0 + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
           ptsTo (ab 0 + 0x394#64) .full tail16) =
          ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using vec24_tail16_pack_36 (ab 0 + 0x380#64) hvec24 ht16
      ipm have htail36 consuming [hq4, hw20, ht16_pts] by Entails.of_eq hpack36
      have hw22_eq : w22v.truncate 32 = word32OfBytesLE tail40 0 := by
        dsimp only [w22v, tail40]; rw [← vec24_word0_eq hvec24]; bv_solve
      ipm goal apply by mdp_blk574_exit ab retPost tailPost a.futPtr a.pollSretPtr (-2#64) w22v ht40 hw22_eq
      ipm goal split left [hsr]; · ipm goal exact hsr
      ipm goal split left [hst']; · ipm goal exact hst'
      ipm goal split left [htail36]; · ipm goal exact htail36
      ipm intro hexit
      ipm have [hs0, hs8, hst1, htail36_2] from hyp hexit
      have hpoll_ok :
          (ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40 ∗
           (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
          PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
        dsimp only [PollReadyVecResultOwn, resultOkNeg2Word, tail40]
        rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
            show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_solve]
        refine Entails.trans ?_ (sepExists_intro _ tail16)
        refine pure_sepConj_intro_left ⟨hsret48, ht16⟩ ?_
        have hstep :
            (ptsToU64 a.pollSretPtr .full (-2#64) ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
            (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ∗
            (ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by sep_perm
        exact Entails.trans hstep (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) (by sep_perm))
      ipm have hpoll_res consuming [hs0, hs8, hptw] by hpoll_ok
      have hex_tail : ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ⊢
          ∃ₛ t : List (BitVec 8), ⌜t.length = 40⌝ ∗ ptsTo (ab 0 + 0x380#64) .full (t.drop 4) :=
        Entails.trans (pure_sepConj_intro_left ht40 Entails.rfl)
          (sepExists_intro (fun t : List (BitVec 8) => ⌜t.length = 40⌝ ∗ ptsTo (ab 0 + 0x380#64) .full (t.drop 4)) tail40)
      ipm have htail_ex consuming [htail36_2] by hex_tail
      ipm goal apply hyp hret; ipm frame
    have h72 :
        (((if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)) ∗
          ptsToU64 (a.futPtr + 224#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (a.futPtr + 232#64) .full bufPtr ∗
          ptsToU64 ((a.futPtr + 232#64) + 8#64) .full (BitVec.ofNat 64 prev.length) ∗
          ptsToUninit (a.futPtr + 248#64) 344 ∗
          ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToU128 (ab 0 + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (ab 0 + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (ab 0 + 0x394#64) 16 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          m.Heap pa2 sa2) ∗
         ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
           ptsToUninit (a.futPtr + 0x280#64) 24 ∗
           PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
           ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
           (∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4)) ∗
           m.Heap pa2 sa2) -∗ retPost [])) ⊢
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 72
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 544#64),
           .int .w64 bufPtr, .int .w64 w22v] := by
      ipm enter as [hin, hret]
      ipm have [hout, hc, hb, hl, huc, hu280, hsr, hst', hq4, hw20, hu16, hptw, hh] from hyp hin
      v5_ipm_do prog_steps_block
      by_cases hcap0 : cap = 0
      · subst hcap0
        simp only [beq_self_eq_true, ↓reduceIte]
        ipm ctx clear [hout]
        v5_ipm_do prog_steps_block
        ipm goal apply by h574_finish; ipm frame
      · have hcapNz : BitVec.ofNat 64 cap ≠ 0#64 := ofNat64_ne_zero hcap0 (by omega)
        rw [beq_eq_false_iff_ne.mpr hcapNz]; simp only [Bool.false_eq_true, ↓reduceIte, hcap0]
        ipm have [hub, hblk] from hyp hout
        v5_ipm_do prog_enter
        mdp_step_ops
        mdp_exec 1, 5, 3, 0, (E.deallocOk bufPtr (24 * cap) pa2 sa2), freeBlockNoRefundSpec, [hub, hblk, hh] by
          ipm goal split left []; · ipm goal pure; exact ⟨by simp, hne⟩
          ipm frame
        ipm intro hh2
        mdp_step_ops
        ipm goal apply by h574_finish; ipm frame
    -- Step b64 -> b72 (prev = []) or b64 -> b65 -> b67 (prev = v :: rest)
    v5_ipm_do prog_steps_block
    cases prev with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      ipm have hback' consuming [H3] by
        Entails.of_eq (by
          by_cases hc0 : cap = 0
          · simp [hc0]
          · simp [hc0, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero] :
          (if cap = 0 then emp
           else RustVecU8SliceOwn m.Block bufPtr .full [] ∗
             if True then ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * 0)) (24 * (cap - 0)) ∗ m.Block bufPtr (24 * cap)
             else emp) =
          (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)))
      ipm goal apply by h72
      ipm goal split left [hback', hcap, hbuf, hlenw, huc344, hu280_24, hsret, hst, H9, H10, hu394_16, hpt_wand, hheap4]
      · ipm frame
      · ipm intro hfin
        ipm have [hrec_u, hpt_u, hpoll_ok, hst1, htail_ex, hheap5] from hyp hfin
        ipm have ⟨pure tail40, pure ht40, h380_36⟩ from hyp htail_ex
        ipm have hctx_s consuming [hheld_s] by hheld_out
        ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa2
        ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
        ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ tail40
        ipm goal apply hyp hk3
        ipm goal split left []
        · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
        · ipm frame
    | cons v rest =>
      have hlenNz : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 :=
        ofNat64_ne_zero (by omega) (by simp at hle hc63; omega)
      have hcapNz : cap ≠ 0 := by simp at hle; omega
      rw [show (v :: rest).length = rest.length + 1 from rfl, beq_eq_false_iff_ne.mpr hlenNz]
      simp only [Bool.false_eq_true, ↓reduceIte, hcapNz]
      ipm have [hsl, htailu, hblk] from hyp H3
      v5_ipm_do prog_steps_block
      ipm goal apply by mdp_drop_prev_slice_b67 E ab retPost tailPost a.futPtr a.pollSretPtr
        (ab 0 + 544#64) bufPtr w22v pa2 sa2 rest v bufPtr (by simp at hle hc24; omega)
      ipm goal split left [hsl]; · ipm goal exact hsl
      ipm goal split left [hheap4]; · ipm goal exact hheap4
      ipm intro hloop
      ipm have [husl, hheap5] from hyp hloop
      ipm have huall consuming [husl, htailu] by
        u_merge (m := 24 * (rest.length + 1)) (n := 24 * (cap - (rest.length + 1))) (k := 24 * cap) (by simp at hle; omega) rfl
      ipm have hout consuming [huall, hblk] by
        Entails.of_eq (by simp [hcapNz] :
          ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap) =
          if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))
      ipm goal apply by h72
      ipm goal split left [hout, hcap, hbuf, hlenw, huc344, hu280_24, hsret, hst, H9, H10, hu394_16, hpt_wand, hheap5]
      · ipm frame
      · ipm intro hfin
        ipm have [hrec_u, hpt_u, hpoll_ok, hst1, htail_ex, hheap6] from hyp hfin
        ipm have ⟨pure tail40, pure ht40, h380_36⟩ from hyp htail_ex
        ipm have hctx_s consuming [hheld_s] by hheld_out
        ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa2
        ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
        ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ tail40
        ipm goal apply hyp hk3
        ipm goal split left []
        · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
        · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b
