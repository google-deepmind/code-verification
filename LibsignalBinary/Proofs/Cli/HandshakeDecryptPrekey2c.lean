/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Common.IpmBalance
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b -- proof-setup: allow-public-import

/-!
# `HandshakeDecryptPrekey2c`: `SessionStructure::clone` Stage 1 (`b244 → b273`)

ProofLib V5 proof of `mdp_clone_stage1` (`+0x1738..+0x1a1c`: `localIdentityPublic`,
`remoteIdentityPublic`, `rootKey`, `senderChain`, and `receiverChains`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Reaches AbiCallOk regsOwn StackBelow emp ptsTo ptsToU32
  ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero emp_sepConj sepConj_emp sepConj_comm
  sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_mono sepImp_intro sepImp_mp)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (vecU8ClonePhysCost vecU8CloneSlotsCost
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  ProtoChainCloneBounded SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_protoChain ClonedVecParts max_malloc_req_lt_pow63)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpHab MdpArgs
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs mdpAllocSpec
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  instMdpElimUninitWpOpsLoad ofNat64_ne_zero
  ab0_bound u_split_ab u_merge_ab u_reclaim8 sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  Words96At ptsTo_eq_words96 peek_rustVecU8_len peek_vecProtoChain_len
  repack_vec_empty unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdpSymAddr_37
  u_reclaim16 mdp_clone_receiver_loop)

public section

/-! ## 1. Stage 1 Costs & Pool Allocator Adapter -/

@[expose] def stage1Phys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + amortizedOptChainClonePhys sd.senderChain +
  amortizedVecChainClonePhys sd.receiverChains

@[expose] def stage1Slots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + amortizedOptChainCloneSlots sd.senderChain +
  amortizedVecChainCloneSlots sd.receiverChains

theorem mdp_pool_alloc_ok {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) (req align pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (mdpAllocSpec PoolHeap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [mdpAllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ PoolHeap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := hpool.alloc_std_ok pa sa rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ PoolHeap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

private theorem unpack_vecProtoChain_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rcs : List ProtoChainData) (hne : rcs.length ≠ 0) :
    VecProtoChainOwn block p .full rcs ⊢
      ∃ₛ (rcCap : Nat) (rcSrcBuf : BitVec 64),
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ rcs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
          rcSrcBuf ≠ 0#64 ∧ rcSrcBuf.toNat % 8 = 0 ∧ rcSrcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcSrcBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        ProtoChainSliceOwn block rcSrcBuf .full rcs ∗
        ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (rcCap - rcs.length)) ∗
        block rcSrcBuf (104 * rcCap) := by
  dsimp only [VecProtoChainOwn]
  refine sepExists_elim fun rcCap => sepExists_elim fun rcSrcBuf => pure_sepConj_elim_left fun hp => ?_
  have hcNe : rcCap ≠ 0 := by omega
  simp only [hcNe, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
  exact pure_sepConj_intro_left hp (by sep_perm)

theorem mdp_materialize_post (addr : BitVec 64) (len : Nat) {Q : SepProp}
    [AtomSep.IPM.ElimUninit Q] :
    (ptsToUninit addr len ∗
      (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗ Q)) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit (Q := Q) addr len _ fun bs hbs => ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ bs)) ?_
  rw [pure_eq_emp hbs]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans (sepConj_mono_left _ (by rw [← sepConj_emp (emp -∗ _)]; exact sepImp_mp _ _)) (sepImp_mp _ _))

theorem mdp_wpOps_elimUninit_pure_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {env : List Val} {k : List Val → SepProp} :
    ∀ (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op),
      AtomSep.IPM.ElimUninit
        (mdpWpOps pl ctx m pops sops ab ((pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) env k) := by
  intro pures
  induction pures generalizing env with
  | nil => intro w av rest; exact instMdpElimUninitWpOpsLoad
  | cons p ps ih =>
    intro w av rest
    rw [List.map_cons, List.cons_append]
    dsimp only [mdpWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]
        change AtomSep.IPM.ElimUninit (emp ∗ _)
        rw [emp_sepConj]
        exact ih w av rest
      · simp only [hd]
        exact ih w av rest
    | _ => exact ih w av rest

theorem mdp_wpBlock_elimUninit_of_pures_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op)
    (hBlk : cliHsMsgDecryptPrekey_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨fun addr len R h => ?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : mdpWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o)
        (mdpWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  rw [hEq]; dsimp only [wpBlockStep]; rw [hBlk]; dsimp only; rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]; change _ ⊢ emp ∗ _; rw [emp_sepConj]
  refine (mdp_wpOps_elimUninit_pure_load pures w av rest).elim_uninit addr len R fun bs hbs => ?_
  have h' := h bs hbs
  rw [hEq] at h'; dsimp only [wpBlockStep] at h'; rw [hBlk] at h'; dsimp only at h'; rw [hOps, hLeak] at h'
  change _ ⊢ emp ∗ _ at h'; rw [emp_sepConj] at h'; exact h'

local instance instMdpElimBupdBlk266 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 266 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 336#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk266 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 266 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 336#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)

/-! ## 2. Sub-Step Lemmas (`b244 → b255 → b259 → b263 → b266 → b273`) -/

private theorem mdp_clone_locId {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (bs : List (BitVec 8)) (sessVer : BitVec 32) (v21 : BitVec 64) (pa sa : Nat)
    (hmax : bs.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost bs ≤ pa) (hsa : vecU8CloneSlotsCost bs ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bs ∗
     ptsToU32 (a.futPtr + 0x240#64) .full sessVer ∗
     ptsToUninit (ab 0 + 0xd0#64) 4 ∗
     PoolHeap pa sa ∗
     (∀ₛ (o1 v21' : BitVec 64),
       (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bs ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sessVer ∗
        ptsToU32 (ab 0 + 0xd0#64) .full sessVer ∗
        ClonedVecParts m.Block o1 bs ∗
        PoolHeap (pa - vecU8ClonePhysCost bs) (sa - vecU8CloneSlotsCost bs)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 255
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 3216#64), .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 v21', .int .w64 o1])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 244
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 3216#64), .int .w64 v21] := by
  ipm enter as [hvec, hver, hud0, hhp, hk]
  by_cases h0 : bs.length = 0
  · ipm have hpk consuming [hvec] by peek_rustVecU8_len m.Block (a.futPtr + 0xf8#64) bs
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0xf8#64) + 16#64 = a.futPtr + 264#64 by bv_omega, h0] :
        ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 264#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0xf8#64) + 16#64 = a.futPtr + 264#64 by bv_omega, h0] :
        ptsToU64 (a.futPtr + 264#64) .full 0#64 = ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length))
    ipm have [hvec_back, hcl] consuming [hlen_back, hvwand] by
      repack_vec_empty m.Block (a.futPtr + 0xf8#64) h0
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 1#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v21
    dsimp only [mdpWpBlock] at *
    rw [h0]; ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU32]
    simp only [h0, Nat.sub_zero, ↓reduceIte, ↓reduceDIte]
    sep_cancel
  · have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
    have hnz : (BitVec.ofNat 64 bs.length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hvec] by unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) bs h0
    ipm have ⟨pure srcBuf, pure hbufBnd, hbuf, hlen, hdata, hvwand⟩ from hyp hunp
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0xf8#64) + 8#64 = a.futPtr + 256#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0xf8#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 256#64) .full srcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0xf8#64) + 16#64 = a.futPtr + 264#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 264#64) .full (BitVec.ofNat 64 bs.length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    have hpa1 : mallocPhysCost bs.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
    have hsa1 : mallocSlotsCost bs.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool bs.length 1 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, hmax, by omega, by omega, hpa1, hsa1⟩
      · ipm frame
    ipm intro pure o1; ipm intro halloc_post
    ipm have ⟨pure ho1_p, ho1_u, ho1_blk, hhp'⟩ from hyp halloc_post
    rcases ho1_p with ⟨ho1_nz, _, ho1_bnd⟩
    v5_ipm_do prog_steps
    rw [beq_eq_false_iff_ne.mpr ho1_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen64 : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
    mdp_exec 0, 3, 3, 1, E.memcpyOk .full bs, memcpyUninitSpec, [ho1_u, hdata] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
      · ipm frame
    ipm intro pure rmem; ipm intro hmem_post
    ipm have [ho1_data, hdata_back, pure _] from hyp hmem_post
    mdp_step_ops
    ipm have [hvec_back, hcl] consuming [hbuf', hlen', hdata_back, hvwand, ho1_data, ho1_blk] by
      Entails.trans (by
        rw [show (a.futPtr + 0xf8#64) + 8#64 = a.futPtr + 256#64 by bv_omega,
            show (a.futPtr + 0xf8#64) + 16#64 = a.futPtr + 264#64 by bv_omega]
        sep_perm :
          (ptsToU64 (a.futPtr + 256#64) .full srcBuf ∗
           ptsToU64 (a.futPtr + 264#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo srcBuf .full bs ∗
           ((ptsToU64 ((a.futPtr + 0xf8#64) + 8#64) .full srcBuf ∗
             ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
             RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bs) ∗
           ptsTo o1 .full bs ∗ m.Block o1 bs.length) ⊢
          (ptsToU64 ((a.futPtr + 0xf8#64) + 8#64) .full srcBuf ∗
           ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) ∗
          ((ptsToU64 ((a.futPtr + 0xf8#64) + 8#64) .full srcBuf ∗
            ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
            RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bs) ∗
          ptsTo o1 .full bs ∗ m.Block o1 bs.length)
        (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) srcBuf o1 h0 hlt63 ho1_nz ho1_bnd)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ o1
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ srcBuf
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU32]
    simp only [h0, ↓reduceIte, ↓reduceDIte]
    sep_cancel

private theorem mdp_clone_remId {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (bs : List (BitVec 8)) (lenLocId v21 o1 : BitVec 64) (pa sa : Nat)
    (hmax : bs.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost bs ≤ pa) (hsa : vecU8CloneSlotsCost bs ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bs ∗
     ptsToUninit (ab 0 + 0x90#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (o2 v21' : BitVec 64),
       (RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bs ∗
        ptsToU64 (ab 0 + 0x90#64) .full o2 ∗
        ClonedVecParts m.Block o2 bs ∗
        PoolHeap (pa - vecU8ClonePhysCost bs) (sa - vecU8CloneSlotsCost bs)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 259
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 0x220#64), .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId,
           .int .w64 v21', .int .w64 (ab 0 + 0x940#64), .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 o1])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 255
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId, .int .w64 v21, .int .w64 o1] := by
  ipm enter as [hvec, hu90, hhp, hk]
  by_cases h0 : bs.length = 0
  · ipm have hpk consuming [hvec] by peek_rustVecU8_len m.Block (a.futPtr + 0x110#64) bs
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x110#64) + 16#64 = a.futPtr + 288#64 by bv_omega, h0] :
        ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 288#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0x110#64) + 16#64 = a.futPtr + 288#64 by bv_omega, h0] :
        ptsToU64 (a.futPtr + 288#64) .full 0#64 = ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length))
    ipm have [hvec_back, hcl] consuming [hlen_back, hvwand] by
      repack_vec_empty m.Block (a.futPtr + 0x110#64) h0
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 1#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v21
    dsimp only [mdpWpBlock] at *
    rw [h0]; ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
    simp only [h0, Nat.sub_zero, ↓reduceIte]
    sep_cancel
  · have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
    have hnz : (BitVec.ofNat 64 bs.length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hvec] by unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) bs h0
    ipm have ⟨pure srcBuf, pure hbufBnd, hbuf, hlen, hdata, hvwand⟩ from hyp hunp
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0x110#64) + 8#64 = a.futPtr + 280#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x110#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 280#64) .full srcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x110#64) + 16#64 = a.futPtr + 288#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 288#64) .full (BitVec.ofNat 64 bs.length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    have hpa1 : mallocPhysCost bs.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
    have hsa1 : mallocSlotsCost bs.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool bs.length 1 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, hmax, by omega, by omega, hpa1, hsa1⟩
      · ipm frame
    ipm intro pure o2; ipm intro halloc_post
    ipm have ⟨pure ho2_p, ho2_u, ho2_blk, hhp'⟩ from hyp halloc_post
    rcases ho2_p with ⟨ho2_nz, _, ho2_bnd⟩
    v5_ipm_do prog_steps
    rw [beq_eq_false_iff_ne.mpr ho2_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen64 : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
    mdp_exec 0, 3, 3, 1, E.memcpyOk .full bs, memcpyUninitSpec, [ho2_u, hdata] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
      · ipm frame
    ipm intro pure rmem; ipm intro hmem_post
    ipm have [ho2_data, hdata_back, pure _] from hyp hmem_post
    mdp_step_ops
    ipm have [hvec_back, hcl] consuming [hbuf', hlen', hdata_back, hvwand, ho2_data, ho2_blk] by
      Entails.trans (by
        rw [show (a.futPtr + 0x110#64) + 8#64 = a.futPtr + 280#64 by bv_omega,
            show (a.futPtr + 0x110#64) + 16#64 = a.futPtr + 288#64 by bv_omega]
        sep_perm :
          (ptsToU64 (a.futPtr + 280#64) .full srcBuf ∗
           ptsToU64 (a.futPtr + 288#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo srcBuf .full bs ∗
           ((ptsToU64 ((a.futPtr + 0x110#64) + 8#64) .full srcBuf ∗
             ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
             RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bs) ∗
           ptsTo o2 .full bs ∗ m.Block o2 bs.length) ⊢
          (ptsToU64 ((a.futPtr + 0x110#64) + 8#64) .full srcBuf ∗
           ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) ∗
          ((ptsToU64 ((a.futPtr + 0x110#64) + 8#64) .full srcBuf ∗
            ptsToU64 ((a.futPtr + 0x110#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
            RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bs) ∗
          ptsTo o2 .full bs ∗ m.Block o2 bs.length)
        (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) srcBuf o2 h0 hlt63 ho2_nz ho2_bnd)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ o2
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ srcBuf
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
    simp only [h0, ↓reduceIte]
    sep_cancel

private theorem mdp_clone_rootKey {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (bs : List (BitVec 8)) (lenLocId v21 lenRemId o1 : BitVec 64) (pa sa : Nat)
    (hmax : bs.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost bs ≤ pa) (hsa : vecU8CloneSlotsCost bs ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bs ∗
     ptsToUninit (ab 0 + 0x38#64) 8 ∗
     ptsToUninit (ab 0 + 0xc8#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (o3 v21' : BitVec 64),
       (RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bs ∗
        ptsToU64 (ab 0 + 0x38#64) .full o3 ∗
        ptsToU64 (ab 0 + 0xc8#64) .full lenRemId ∗
        ClonedVecParts m.Block o3 bs ∗
        PoolHeap (pa - vecU8ClonePhysCost bs) (sa - vecU8CloneSlotsCost bs)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 263
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 0x220#64), .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId,
           .int .w64 v21', .int .w64 (ab 0 + 0x940#64), .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 o1])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 259
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId,
       .int .w64 v21, .int .w64 (ab 0 + 0x940#64), .int .w64 lenRemId, .int .w64 o1] := by
  ipm enter as [hvec, hu38, huc8, hhp, hk]
  by_cases h0 : bs.length = 0
  · ipm have hpk consuming [hvec] by peek_rustVecU8_len m.Block (a.futPtr + 0x128#64) bs
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x128#64) + 16#64 = a.futPtr + 312#64 by bv_omega, h0] :
        ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 312#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0x128#64) + 16#64 = a.futPtr + 312#64 by bv_omega, h0] :
        ptsToU64 (a.futPtr + 312#64) .full 0#64 = ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length))
    ipm have [hvec_back, hcl] consuming [hlen_back, hvwand] by
      repack_vec_empty m.Block (a.futPtr + 0x128#64) h0
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 1#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v21
    dsimp only [mdpWpBlock] at *
    rw [h0]; ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
    simp only [h0, Nat.sub_zero, ↓reduceIte]
    sep_cancel
  · have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
    have hnz : (BitVec.ofNat 64 bs.length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hvec] by unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) bs h0
    ipm have ⟨pure srcBuf, pure hbufBnd, hbuf, hlen, hdata, hvwand⟩ from hyp hunp
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0x128#64) + 8#64 = a.futPtr + 304#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x128#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 304#64) .full srcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x128#64) + 16#64 = a.futPtr + 312#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 312#64) .full (BitVec.ofNat 64 bs.length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    have hpa1 : mallocPhysCost bs.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
    have hsa1 : mallocSlotsCost bs.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool bs.length 1 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, hmax, by omega, by omega, hpa1, hsa1⟩
      · ipm frame
    ipm intro pure o3; ipm intro halloc_post
    ipm have ⟨pure ho3_p, ho3_u, ho3_blk, hhp'⟩ from hyp halloc_post
    rcases ho3_p with ⟨ho3_nz, _, ho3_bnd⟩
    v5_ipm_do prog_steps
    rw [beq_eq_false_iff_ne.mpr ho3_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen64 : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
    mdp_exec 0, 3, 3, 1, E.memcpyOk .full bs, memcpyUninitSpec, [ho3_u, hdata] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
      · ipm frame
    ipm intro pure rmem; ipm intro hmem_post
    ipm have [ho3_data, hdata_back, pure _] from hyp hmem_post
    mdp_step_ops
    ipm have [hvec_back, hcl] consuming [hbuf', hlen', hdata_back, hvwand, ho3_data, ho3_blk] by
      Entails.trans (by
        rw [show (a.futPtr + 0x128#64) + 8#64 = a.futPtr + 304#64 by bv_omega,
            show (a.futPtr + 0x128#64) + 16#64 = a.futPtr + 312#64 by bv_omega]
        sep_perm :
          (ptsToU64 (a.futPtr + 304#64) .full srcBuf ∗
           ptsToU64 (a.futPtr + 312#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo srcBuf .full bs ∗
           ((ptsToU64 ((a.futPtr + 0x128#64) + 8#64) .full srcBuf ∗
             ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
             RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bs) ∗
           ptsTo o3 .full bs ∗ m.Block o3 bs.length) ⊢
          (ptsToU64 ((a.futPtr + 0x128#64) + 8#64) .full srcBuf ∗
           ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) ∗
          ((ptsToU64 ((a.futPtr + 0x128#64) + 8#64) .full srcBuf ∗
            ptsToU64 ((a.futPtr + 0x128#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
            RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bs) ∗
          ptsTo o3 .full bs ∗ m.Block o3 bs.length)
        (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) srcBuf o3 h0 hlt63 ho3_nz ho3_bnd)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ o3
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ srcBuf
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk2
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
    simp only [h0, ↓reduceIte]
    sep_cancel

private theorem mdp_clone_senderChain {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    {sp0 : BitVec 64} (ab : AllocaId → BitVec 64) (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (sc : Option ProtoChainData) (prevCtr : BitVec 32)
    (lenLocId v21 lenRootKey o1 : BitVec 64) (pa sa : Nat)
    (hsc_bnd : match sc with | none => True | some c => ProtoChainCloneBounded c)
    (hpa : amortizedOptChainClonePhys sc ≤ pa) (hsa : amortizedOptChainCloneSlots sc ≤ sa) :
    (OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
     ptsToU32 (a.futPtr + 0x244#64) .full prevCtr ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗
     ptsToUninit (ab 0 + 0x44#64) 4 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
     ptsToUninit (ab 0 + 0x940#64) 96 ∗
     PoolHeap pa sa ∗
     (∀ₛ (scW0 : BitVec 64) (scTail96 : List (BitVec 8)),
       (⌜scTail96.length = 96⌝ ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
        ptsToU32 (a.futPtr + 0x244#64) .full prevCtr ∗
        ptsToU64 (ab 0 + 0x30#64) .full scW0 ∗
        ptsToU32 (ab 0 + 0x44#64) .full prevCtr ∗
        ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
        Words96At (ab 0 + 0x940#64) scTail96 ∗
        ((ptsToU64 (ab 0 + 0xb30#64) .full scW0 ∗ Words96At (ab 0 + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 0xb30#64) .full sc) ∗
        PoolHeap (pa - amortizedOptChainClonePhys sc) (sa - amortizedOptChainCloneSlots sc)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 266
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
           .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId, .int .w64 v21,
           .int .w64 (ab 0 + 0x940#64), .int .w64 lenRootKey, .int .w64 o1])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 263
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId,
       .int .w64 v21, .int .w64 (ab 0 + 0x940#64), .int .w64 lenRootKey, .int .w64 o1] := by
  ipm enter as [hsc, hctr, hu30, hu44, hu3f0, hu940, hhp, hk]
  have hb30_104 : (ab 0 + 0xb30#64).toNat + 104 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0xb30) (len := 104) (by omega)
  cases sc with
  | none =>
    dsimp only [OptProtoChainOwn] at *
    ipm have ⟨pure t96, pure hsc_p, hw0, ht96⟩ from hyp hsc
    rcases hsc_p with ⟨h188_104, ht96_len⟩
    v5_ipm_do prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm goal apply by mdp_materialize_post (ab 0 + 0x940#64) 96
    ipm goal split left [hu940]; · ipm goal exact hu940
    ipm intro pure scTail96; ipm intro pure hsc96; ipm intro hsc96_pts
    ipm have hsc_w96 consuming [hsc96_pts] by Entails.of_eq (ptsTo_eq_words96 (ab 0 + 0x940#64) hsc96)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ vecNoneNicheWord
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ scTail96
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk2
    ipm goal split left []
    · ipm goal pure; exact hsc96
    · ipm have hsc_back consuming [hw0, ht96] by
        Entails.trans (pure_sepConj_intro_left ⟨h188_104, ht96_len⟩ Entails.rfl)
          (sepExists_intro (Φ := fun tail : List (BitVec 8) =>
            ⌜(a.futPtr + 0x188#64).toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
            ptsToU64 (a.futPtr + 0x188#64) .full vecNoneNicheWord ∗
            ptsTo ((a.futPtr + 0x188#64) + 8#64) .full tail) t96)
      have hwand : emp ⊢
          ((ptsToU64 (ab 0 + 0xb30#64) .full vecNoneNicheWord ∗ Words96At (ab 0 + 0xb38#64) scTail96) -∗
            OptProtoChainOwn m.Block (ab 0 + 0xb30#64) .full none) :=
        sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj _))
          (Entails.trans (sepConj_mono_right _ (Entails.of_eq (ptsTo_eq_words96 (ab 0 + 0xb38#64) hsc96).symm))
            (Entails.trans (by
              rw [show (ab 0 + 0xb30#64) + 8#64 = ab 0 + 0xb38#64 by bv_omega]; exact Entails.rfl :
              (ptsToU64 (ab 0 + 0xb30#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0xb38#64) .full scTail96) ⊢
              (ptsToU64 (ab 0 + 0xb30#64) .full vecNoneNicheWord ∗ ptsTo ((ab 0 + 0xb30#64) + 8#64) .full scTail96))
              (Entails.trans (pure_sepConj_intro_left ⟨hb30_104, hsc96⟩ Entails.rfl)
                (sepExists_intro (Φ := fun tail : List (BitVec 8) =>
                  ⌜(ab 0 + 0xb30#64).toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
                  ptsToU64 (ab 0 + 0xb30#64) .full vecNoneNicheWord ∗
                  ptsTo ((ab 0 + 0xb30#64) + 8#64) .full tail) scTail96)))))
      ipm exit
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hwand) ?_)
      dsimp only [Val.encodeLE, Val.asInt, OptProtoChainOwn, amortizedOptChainClonePhys, amortizedOptChainCloneSlots, ptsToU64, ptsToU32]
      simp only [Nat.sub_zero, ↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
      sep_cancel
  | some ch =>
    dsimp only [OptProtoChainOwn, amortizedOptChainClonePhys, amortizedOptChainCloneSlots] at *
    have h3f0_104 : (ab 0 + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 :=
      ab0_bound hab (off := 0x3f0) (len := 104) (by omega)
    ipm have hpk consuming [hsc] by protoChain_peek_cap m.Block (a.futPtr + 0x188#64) ch
    ipm have ⟨pure cap0, pure hcap63, hcap_pts, hch_wand⟩ from hyp hpk
    v5_ipm_do prog_steps_block
    rw [ofNat64_add_one_ne_zero hcap63]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hsc_back consuming [hcap_pts, hch_wand] by
      sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 cap0)) _
    v5_ipm_do (prog_enter; prog_steps)
    ipm goal apply by
      mdp_wp_abi_1 37 14 2 (xs := [ab 0 + 1008#64, a.futPtr + 392#64])
        (abi := amortizedProtoChainCloneSpec PoolHeap m.Block m.Block (ab 0 + 1008#64) (a.futPtr + 392#64) .full ch pa sa m.mallocStackNeed)
        (by dsimp only [amortizedProtoChainCloneSpec, mdpMcs]; omega)
        (hpool.chain_clone_ok m.Block (ab 0 + 1008#64) (a.futPtr + 392#64) .full ch pa sa)
        (mdpSymAddr_37 pl) (by decide +kernel) (by rfl) (by rfl)
        (fun _ => rfl) (fun _ _ => rfl)
    ipm goal split left [hu3f0, hsc_back, hhp]
    · dsimp only [amortizedProtoChainCloneSpec, mdpRegsOfGprs]
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, h3f0_104, hsc_bnd, hpa, hsa⟩
      · ipm frame
    · ipm intro pure r0; ipm intro hcl
      dsimp only [amortizedProtoChainCloneSpec] at *
      ipm have [hcl_dst, hsc_orig, hhp'] from hyp hcl
      ipm have hcl_raw consuming [hcl_dst] by
        reloc_protoChain m.Block .full ch (ab 0 + 1008#64) (ab 0 + 0xb30#64) hb30_104
      ipm have ⟨pure bs104, pure hbs104, hbytes, hrepack⟩ from hyp hcl_raw
      let scW0 := word64OfBytesLE bs104 0
      let scTail96 := bs104.drop 8
      have hsc96 : scTail96.length = 96 := by simp [scTail96, hbs104]
      have hsplit104 : ptsTo (ab 0 + 1008#64) .full bs104 =
          (ptsToU64 (ab 0 + 1008#64) .full scW0 ∗ Words96At (ab 0 + 1016#64) scTail96) := by
        rw [split_ptsTo_word64 (ab 0 + 1008#64) (n := 96) hbs104,
            show (ab 0 + 1008#64) + 8#64 = ab 0 + 1016#64 by bv_omega,
            ptsTo_eq_words96 (ab 0 + 1016#64) hsc96]
      ipm have [hs0, [hs1, hs2, hs3, hs4, hs5, hs6]] consuming [hbytes] by
        Entails.of_eq (by
          have h := hsplit104
          dsimp only [Words96At] at h
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
          exact h)
      ipm have [hd0, hd_r1] consuming [hu940] by u_split_ab (ab 0) 0x940 16 80 0x950
      ipm have [hd1, hd_r2] consuming [hd_r1] by u_split_ab (ab 0) 0x950 16 64 0x960
      ipm have [hd2, hd_r3] consuming [hd_r2] by u_split_ab (ab 0) 0x960 16 48 0x970
      ipm have [hd3, hd_r4] consuming [hd_r3] by u_split_ab (ab 0) 0x970 16 32 0x980
      ipm have [hd4, hd5] consuming [hd_r4] by u_split_ab (ab 0) 0x980 16 16 0x990
      dsimp only [mdpWpOps]
      mdp_step_ops
      ipm update hu0 consuming [hs0] by u_reclaim8 _ _
      ipm update hu1 consuming [hs1] by u_reclaim16 _ _
      ipm update hu2 consuming [hs2] by u_reclaim16 _ _
      ipm update hu3 consuming [hs3] by u_reclaim16 _ _
      ipm update hu4 consuming [hs4] by u_reclaim16 _ _
      ipm update hu5 consuming [hs5] by u_reclaim16 _ _
      ipm update hu6 consuming [hs6] by u_reclaim16 _ _
      ipm have hu01 consuming [hu0, hu1] by u_merge_ab (ab 0) 1008 8 16 1016
      ipm have hu02 consuming [hu01, hu2] by u_merge_ab (ab 0) 1008 24 16 1032
      ipm have hu03 consuming [hu02, hu3] by u_merge_ab (ab 0) 1008 40 16 1048
      ipm have hu04 consuming [hu03, hu4] by u_merge_ab (ab 0) 1008 56 16 1064
      ipm have hu05 consuming [hu04, hu5] by u_merge_ab (ab 0) 1008 72 16 1080
      ipm have hu104 consuming [hu05, hu6] by u_merge_ab (ab 0) 1008 88 16 1096
      have hrejoin_b30 : (ptsToU64 (ab 0 + 0xb30#64) .full scW0 ∗ Words96At (ab 0 + 0xb38#64) scTail96) =
          ptsTo (ab 0 + 0xb30#64) .full bs104 := by
        rw [split_ptsTo_word64 (ab 0 + 0xb30#64) (n := 96) hbs104,
            show (ab 0 + 0xb30#64) + 8#64 = ab 0 + 0xb38#64 by bv_omega,
            ptsTo_eq_words96 (ab 0 + 0xb38#64) hsc96]
      ipm have hwand consuming [hrepack] by
        Entails.of_eq (by rw [← hrejoin_b30] :
          (ptsTo (ab 0 + 0xb30#64) .full bs104 -∗ ProtoChainOwn m.Block (ab 0 + 0xb30#64) .full ch) =
          ((ptsToU64 (ab 0 + 0xb30#64) .full scW0 ∗ Words96At (ab 0 + 0xb38#64) scTail96) -∗
            ProtoChainOwn m.Block (ab 0 + 0xb30#64) .full ch))
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ scW0
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ scTail96
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk2
      ipm goal split left []
      · ipm goal pure; exact hsc96
      · ipm exit
        dsimp only [Val.encodeLE, Val.asInt, Val.as128, OptProtoChainOwn, Words96At, ptsToU64, ptsToU32, ptsToU128]
        simp only [↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
        sep_cancel

private theorem mdp_clone_receiverChains {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    {sp0 : BitVec 64} (ab : AllocaId → BitVec 64) (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (rcs : List ProtoChainData)
    (lenLocId v21 lenRootKey o1 : BitVec 64) (pa sa : Nat)
    (hrc_max : 104 * rcs.length ≤ MAX_MALLOC_REQ)
    (hrc_all : ∀ c ∈ rcs, ProtoChainCloneBounded c)
    (hpa : amortizedVecChainClonePhys rcs ≤ pa) (hsa : amortizedVecChainCloneSlots rcs ≤ sa) :
    (VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full rcs ∗
     ptsToUninit (ab 0 + 0x48#64) 16 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
     PoolHeap pa sa ∗
     (∀ₛ (rcOut v21' v22' : BitVec 64),
       (VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full rcs ∗
        ptsToU64 (ab 0 + 0x48#64) .full lenRootKey ∗
        ptsToU64 (ab 0 + 0x50#64) .full o1 ∗
        ptsToU64 (ab 0 + 0x70#64) .full lenLocId ∗
        ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
        ((ptsToU64 (ab 0 + 0xae8#64) .full (BitVec.ofNat 64 rcs.length) ∗
          ptsToU64 (ab 0 + 0xaf0#64) .full rcOut ∗
          ptsToU64 (ab 0 + 0xaf8#64) .full (BitVec.ofNat 64 rcs.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 0xae8#64) .full rcs) ∗
        PoolHeap (pa - amortizedVecChainClonePhys rcs) (sa - amortizedVecChainCloneSlots rcs)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 273
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
           .int .w64 (BitVec.ofNat 64 rcs.length), .int .w64 (ab 0 + 3216#64),
           .int .w64 v21', .int .w64 v22', .int .w64 rcOut])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 266
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
       .int .w64 (ab 0 + 3216#64), .int .w64 lenLocId, .int .w64 v21,
       .int .w64 (ab 0 + 0x940#64), .int .w64 lenRootKey, .int .w64 o1] := by
  ipm enter as [hrcs, hu48, hu70, hu3f0, hhp, hk]
  ipm have [hu48a, hu50] consuming [hu48] by u_split_ab (ab 0) 0x48 8 8 0x50
  have hae8_24 : (ab 0 + 0xae8#64).toNat + 24 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0xae8) (len := 24) (by omega)
  cases rcs with
  | nil =>
    ipm have hpk consuming [hrcs] by peek_vecProtoChain_len m.Block (a.futPtr + 0x140#64) []
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x140#64) + 16#64 = a.futPtr + 336#64 by bv_omega, List.length_nil] :
        ptsToU64 ((a.futPtr + 0x140#64) + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoChainData).length) =
        ptsToU64 (a.futPtr + 336#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0x140#64) + 16#64 = a.futPtr + 336#64 by bv_omega, List.length_nil] :
        ptsToU64 (a.futPtr + 336#64) .full 0#64 =
        ptsToU64 ((a.futPtr + 0x140#64) + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoChainData).length))
    ipm have hrcs_back consuming [hlen_back, hvwand] by
      sepImp_mp_swap (ptsToU64 ((a.futPtr + 0x140#64) + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoChainData).length)) _
    have hwand : emp ⊢
        ((ptsToU64 (ab 0 + 0xae8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xaf0#64) .full 8#64 ∗
          ptsToU64 (ab 0 + 0xaf8#64) .full 0#64) -∗
          VecProtoChainOwn m.Block (ab 0 + 0xae8#64) .full []) :=
      sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj _)) (by
        dsimp only [VecProtoChainOwn]
        rw [show (ab 0 + 0xae8#64) + 8#64 = ab 0 + 0xaf0#64 by bv_omega,
            show (ab 0 + 0xae8#64) + 16#64 = ab 0 + 0xaf8#64 by bv_omega]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine Entails.trans ?_ (sepExists_intro _ 8#64)
        simp only [List.length_nil, ↓reduceIte, sepConj_emp]
        exact pure_sepConj_intro_left ⟨hae8_24, Nat.le_refl 0, by omega, by omega, by decide, by decide, by omega⟩ Entails.rfl))
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 8#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v21
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ (ab 0 + 0x940#64)
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk3
    ipm exit
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hwand) ?_)
    dsimp only [Val.encodeLE, Val.asInt, amortizedVecChainClonePhys, amortizedVecChainCloneSlots, ptsToU64]
    simp only [List.length_nil]
    sep_cancel
  | cons ch chs =>
    have hne : (ch :: chs).length ≠ 0 := by simp
    have hlt63 : (ch :: chs).length < 2 ^ 63 := by
      have h63 := max_malloc_req_lt_pow63; omega
    have hnz : (BitVec.ofNat 64 (ch :: chs).length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hrcs] by unpack_vecProtoChain_nonempty m.Block (a.futPtr + 0x140#64) (ch :: chs) hne
    ipm have ⟨pure rcCap, pure rcSrcBuf, pure hrcp, hcap, hbuf, hlen, hslice, htail, hblk⟩ from hyp hunp
    rcases hrcp with ⟨h24, hle, hcap63, h104cap63, hbufNz, hbufAl, hbufBnd⟩
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0x140#64) + 8#64 = a.futPtr + 328#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x140#64) + 8#64) .full rcSrcBuf = ptsToU64 (a.futPtr + 328#64) .full rcSrcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x140#64) + 16#64 = a.futPtr + 336#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x140#64) + 16#64) .full (BitVec.ofNat 64 (ch :: chs).length) =
        ptsToU64 (a.futPtr + 336#64) .full (BitVec.ofNat 64 (ch :: chs).length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    have hpa_al : mallocPhysCost (104 * (ch :: chs).length) ≤ pa := by
      dsimp only [amortizedVecChainClonePhys] at hpa; simp only [hne, ↓reduceIte] at hpa; omega
    have hsa_al : mallocSlotsCost (104 * (ch :: chs).length) ≤ sa := by
      dsimp only [amortizedVecChainCloneSlots] at hsa; simp only [hne, ↓reduceIte] at hsa; omega
    have hmul104 : BitVec.ofNat 64 (ch :: chs).length * 104#64 = BitVec.ofNat 64 (104 * (ch :: chs).length) := by
      rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool (104 * (ch :: chs).length) 8 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨by rw [← hmul104], rfl, by simp; omega, hrc_max, by omega, by simp; omega, hpa_al, hsa_al⟩
      · ipm frame
    ipm intro pure rcOut; ipm intro halloc_post
    ipm have ⟨pure hrc_out_p, hrc_u, hrc_blk, hhp'⟩ from hyp halloc_post
    rcases hrc_out_p with ⟨hrcOut_nz, hrcOut_al16, hrcOut_bnd⟩
    v5_ipm_do prog_steps
    rw [beq_eq_false_iff_ne.mpr hrcOut_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_steps_block
    have htot64 : 104 * (ch :: chs).length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hrc_max (Nat.lt_trans max_malloc_req_lt_pow63 (by decide))
    rw [hmul104]
    ipm have hrc_u0 consuming [hrc_u] by
      Entails.of_eq (by rw [BitVec.add_zero] :
        ptsToUninit rcOut (104 * (ch :: chs).length) = ptsToUninit (rcOut + BitVec.ofNat 64 0) (104 * (ch :: chs).length))
    ipm goal apply by
      mdp_clone_receiver_loop hpool ab hab retPost tailPost a rcOut (BitVec.ofNat 64 (ch :: chs).length) (104 * (ch :: chs).length)
        htot64 chs ch 0 rcSrcBuf (pa - mallocPhysCost (104 * (ch :: chs).length)) (sa - mallocSlotsCost (104 * (ch :: chs).length))
        (by omega) (by rw [BitVec.add_zero]; exact hrcOut_bnd) hrc_all
        (by dsimp only [amortizedVecChainClonePhys] at hpa; simp only [hne, ↓reduceIte] at hpa; omega)
        (by dsimp only [amortizedVecChainCloneSlots] at hsa; simp only [hne, ↓reduceIte] at hsa; omega)
    ipm goal split left [hu3f0]; · ipm goal exact hu3f0
    ipm goal split left [hslice]; · ipm goal exact hslice
    ipm goal split left [hrc_u0]; · ipm goal exact hrc_u0
    ipm goal split left [hhp']; · ipm goal exact hhp'
    ipm intro hloop_post
    ipm have [hu3f0', hslice_back, hrc_out_slice, hhp_out] from hyp hloop_post
    ipm have hrc_out_slice' consuming [hrc_out_slice] by
      Entails.of_eq (by rw [BitVec.add_zero] :
        ProtoChainSliceOwn m.Block (rcOut + BitVec.ofNat 64 0) .full (ch :: chs) = ProtoChainSliceOwn m.Block rcOut .full (ch :: chs))
    ipm have hrcs_back consuming [hcap, hbuf', hlen', hslice_back, htail, hblk] by
      (show (ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 rcCap) ∗
          ptsToU64 (a.futPtr + 328#64) .full rcSrcBuf ∗
          ptsToU64 (a.futPtr + 336#64) .full (BitVec.ofNat 64 (ch :: chs).length) ∗
          ProtoChainSliceOwn m.Block rcSrcBuf .full (ch :: chs) ∗
          ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * (ch :: chs).length)) (104 * (rcCap - (ch :: chs).length)) ∗
          m.Block rcSrcBuf (104 * rcCap)) ⊢ VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full (ch :: chs) by
        have hcNe : rcCap ≠ 0 := by omega
        dsimp only [VecProtoChainOwn]
        refine Entails.trans ?_ (sepExists_intro _ rcCap)
        refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
        simp only [hcNe, ↓reduceIte]
        rw [show (a.futPtr + 0x140#64) + 8#64 = a.futPtr + 328#64 by bv_omega,
            show (a.futPtr + 0x140#64) + 16#64 = a.futPtr + 336#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨h24, hle, hcap63, h104cap63, hbufNz, hbufAl, hbufBnd⟩ Entails.rfl)
    have h104len63 : 104 * (ch :: chs).length < 2 ^ 63 := Nat.lt_of_le_of_lt hrc_max max_malloc_req_lt_pow63
    have hrcOut_al8 : rcOut.toNat % 8 = 0 := by omega
    ipm have hwand consuming [hrc_out_slice', hrc_blk] by
      (sepImp_intro (show ((ProtoChainSliceOwn m.Block rcOut .full (ch :: chs) ∗ m.Block rcOut (104 * (ch :: chs).length)) ∗
          (ptsToU64 (ab 0 + 0xae8#64) .full (BitVec.ofNat 64 (ch :: chs).length) ∗
           ptsToU64 (ab 0 + 0xaf0#64) .full rcOut ∗
           ptsToU64 (ab 0 + 0xaf8#64) .full (BitVec.ofNat 64 (ch :: chs).length))) ⊢
          VecProtoChainOwn m.Block (ab 0 + 0xae8#64) .full (ch :: chs) by
        dsimp only [VecProtoChainOwn]
        have hlenNe : (ch :: chs).length ≠ 0 := hne
        refine Entails.trans ?_ (sepExists_intro _ (ch :: chs).length)
        refine Entails.trans ?_ (sepExists_intro _ rcOut)
        simp only [hlenNe, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero]
        rw [show (ab 0 + 0xae8#64) + 8#64 = ab 0 + 0xaf0#64 by bv_omega,
            show (ab 0 + 0xae8#64) + 16#64 = ab 0 + 0xaf8#64 by bv_omega]
        exact Entails.trans (by sep_perm)
          (pure_sepConj_intro_left ⟨hae8_24, Nat.le_refl _, hlt63, h104len63, hrcOut_nz, hrcOut_al8, hrcOut_bnd⟩ Entails.rfl)))
    ipm have hhp_final consuming [hhp_out] by
      Entails.of_eq (by
        dsimp only [amortizedVecChainClonePhys, amortizedVecChainCloneSlots]
        simp only [hne, ↓reduceIte]
        rw [Nat.sub_sub, Nat.sub_sub] :
        PoolHeap (pa - mallocPhysCost (104 * (ch :: chs).length) - amortizedChainSliceClonePhys (ch :: chs))
                 (sa - mallocSlotsCost (104 * (ch :: chs).length) - amortizedChainSliceCloneSlots (ch :: chs)) =
        PoolHeap (pa - amortizedVecChainClonePhys (ch :: chs)) (sa - amortizedVecChainCloneSlots (ch :: chs)))
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ rcOut
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 (104 * (ch :: chs).length))
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 (104 * (ch :: chs).length))
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk3
    ipm exit
    dsimp only [Val.encodeLE, Val.asInt, ptsToU64]
    sep_cancel

/-! ## 3. Composed `mdp_clone_stage1` (`b244 → b273`) -/

theorem mdp_clone_stage1 {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    {sp0 : BitVec 64} (ab : AllocaId → BitVec 64) (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (sd : ProtoSessionData) (v21 : BitVec 64) (pa sa : Nat)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1Phys sd ≤ pa) (hsa : stage1Slots sd ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
     RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
     RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
     VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
     OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
     ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
     ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
     ptsToUninit (ab 0 + 0x44#64) 4 ∗ ptsToUninit (ab 0 + 0x48#64) 16 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗ ptsToUninit (ab 0 + 0x90#64) 8 ∗
     ptsToUninit (ab 0 + 0xc8#64) 8 ∗ ptsToUninit (ab 0 + 0xd0#64) 4 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 104 ∗ ptsToUninit (ab 0 + 0x940#64) 96 ∗
     PoolHeap pa sa ∗
     (∀ₛ (o1 o2 o3 scW0 rcOut v21' v22' : BitVec 64) (scTail96 : List (BitVec 8)),
       (⌜scTail96.length = 96⌝ ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 0x30#64) .full scW0 ∗ ptsToU64 (ab 0 + 0x38#64) .full o3 ∗
        ptsToU32 (ab 0 + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 0x50#64) .full o1 ∗
        ptsToU64 (ab 0 + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 0x90#64) .full o2 ∗
        ptsToU64 (ab 0 + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (ab 0 + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (ab 0 + 0x3f0#64) 104 ∗ Words96At (ab 0 + 0x940#64) scTail96 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (ab 0 + 0xb30#64) .full scW0 ∗ Words96At (ab 0 + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 0xb30#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 0xaf0#64) .full rcOut ∗
          ptsToU64 (ab 0 + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 0xae8#64) .full sd.receiverChains) ∗
        PoolHeap (pa - stage1Phys sd) (sa - stage1Slots sd)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 273
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (ab 0 + 3216#64),
           .int .w64 v21', .int .w64 v22', .int .w64 rcOut])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 244
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 3216#64), .int .w64 v21] := by
  rcases hcl_bnd with ⟨hloc_max, hrem_max, hrt_max, hsc_bnd, hrc_max, hrc_all, _⟩
  dsimp only [stage1Phys, stage1Slots] at hpa hsa
  ipm enter as [hloc, hrem, hrt, hrcs, hsc, hver, hctr, hu30, hu38, hu44, hu48, hu70, hu90, huc8, hud0, hu3f0, hu940, hhp, hk]
  ipm goal apply by
    mdp_clone_locId E hpool ab retPost tailPost a sd.localIdentityPublic sd.sessionVersion v21 pa sa
      hloc_max (by omega) (by omega)
  ipm goal split left [hloc]; · ipm goal exact hloc
  ipm goal split left [hver]; · ipm goal exact hver
  ipm goal split left [hud0]; · ipm goal exact hud0
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure o1; ipm intro pure v21_1; ipm intro h1
  ipm have [hloc, hver, hd0, hcl1, hhp] from hyp h1
  ipm goal apply by
    mdp_clone_remId E hpool ab retPost tailPost a sd.remoteIdentityPublic
      (BitVec.ofNat 64 sd.localIdentityPublic.length) v21_1 o1
      (pa - vecU8ClonePhysCost sd.localIdentityPublic) (sa - vecU8CloneSlotsCost sd.localIdentityPublic)
      hrem_max (by omega) (by omega)
  ipm goal split left [hrem]; · ipm goal exact hrem
  ipm goal split left [hu90]; · ipm goal exact hu90
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure o2; ipm intro pure v21_2; ipm intro h2
  ipm have [hrem, h90, hcl2, hhp] from hyp h2
  ipm goal apply by
    mdp_clone_rootKey E hpool ab retPost tailPost a sd.rootKey
      (BitVec.ofNat 64 sd.localIdentityPublic.length) v21_2
      (BitVec.ofNat 64 sd.remoteIdentityPublic.length) o1
      (pa - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic)
      (sa - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic)
      hrt_max (by omega) (by omega)
  ipm goal split left [hrt]; · ipm goal exact hrt
  ipm goal split left [hu38]; · ipm goal exact hu38
  ipm goal split left [huc8]; · ipm goal exact huc8
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure o3; ipm intro pure v21_3; ipm intro h3
  ipm have [hrt, h38, hc8, hcl3, hhp] from hyp h3
  ipm goal apply by
    mdp_clone_senderChain hpool ab hab retPost tailPost a sd.senderChain sd.previousCounter
      (BitVec.ofNat 64 sd.localIdentityPublic.length) v21_3
      (BitVec.ofNat 64 sd.rootKey.length) o1
      (pa - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey)
      (sa - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey)
      hsc_bnd (by omega) (by omega)
  ipm goal split left [hsc]; · ipm goal exact hsc
  ipm goal split left [hctr]; · ipm goal exact hctr
  ipm goal split left [hu30]; · ipm goal exact hu30
  ipm goal split left [hu44]; · ipm goal exact hu44
  ipm goal split left [hu3f0]; · ipm goal exact hu3f0
  ipm goal split left [hu940]; · ipm goal exact hu940
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure scW0; ipm intro pure scTail96; ipm intro h4
  ipm have ⟨pure hsc96, hsc, hctr, h30, h44, hu3f0, hw96, hsc_wand, hhp⟩ from hyp h4
  ipm goal apply by
    mdp_clone_receiverChains E hpool ab hab retPost tailPost a sd.receiverChains
      (BitVec.ofNat 64 sd.localIdentityPublic.length) v21_3
      (BitVec.ofNat 64 sd.rootKey.length) o1
      (pa - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic -
        vecU8ClonePhysCost sd.rootKey - amortizedOptChainClonePhys sd.senderChain)
      (sa - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic -
        vecU8CloneSlotsCost sd.rootKey - amortizedOptChainCloneSlots sd.senderChain)
      hrc_max hrc_all (by omega) (by omega)
  ipm goal split left [hrcs]; · ipm goal exact hrcs
  ipm goal split left [hu48]; · ipm goal exact hu48
  ipm goal split left [hu70]; · ipm goal exact hu70
  ipm goal split left [hu3f0]; · ipm goal exact hu3f0
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure rcOut; ipm intro pure v21'; ipm intro pure v22'; ipm intro h5
  ipm have [hrcs, h48, h50, h70, hu3f0, hrc_wand, hhp] from hyp h5
  ipm have hhp_final consuming [hhp] by
    Entails.of_eq (by
      dsimp only [stage1Phys, stage1Slots]
      repeat rw [Nat.sub_sub]
      simp only [Nat.add_assoc] :
      PoolHeap (pa - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic -
          vecU8ClonePhysCost sd.rootKey - amortizedOptChainClonePhys sd.senderChain -
          amortizedVecChainClonePhys sd.receiverChains)
        (sa - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic -
          vecU8CloneSlotsCost sd.rootKey - amortizedOptChainCloneSlots sd.senderChain -
          amortizedVecChainCloneSlots sd.receiverChains) =
      PoolHeap (pa - stage1Phys sd) (sa - stage1Slots sd))
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ o1
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ o2
  ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ o3
  ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ scW0
  ipm have hk5 consuming [hk4] by AtomSep.sepForall_elim _ rcOut
  ipm have hk6 consuming [hk5] by AtomSep.sepForall_elim _ v21'
  ipm have hk7 consuming [hk6] by AtomSep.sepForall_elim _ v22'
  ipm have hk8 consuming [hk7] by AtomSep.sepForall_elim _ scTail96
  ipm goal apply hyp hk8
  ipm goal split left []
  · ipm goal pure; exact hsc96
  · ipm frame

end

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
