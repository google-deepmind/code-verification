/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `HandshakeDecryptPrekey2b`: Stage B Error Forwarder (`b247`), Frame Setup (`b243`), & `receiver_chains` Loop (`b269`)

ProofLib V5 lemmas for:
1. `mdp_err_from_b247`: `b247` (`+0x1774`) → `b252` (`+0x1858`) → `b565` (`+0x3558`) error forwarder.
2. `mdp_setup_b243_some`: `b243` (`+0x16b4`) frame setup branching to `b244`.
3. `mdp_clone_receiver_loop`: `b269` (`+0x19c0`) → `b270` (`+0x19c8`) → `b271`/`b273` (`+0x1a1c`) `Vec<Chain>` clone loop.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProtoSessionData ProtoChainData
  SessionRecordRawOwn OptSessionStructureOwn SessionStructureOwn
  ProtoChainOwn ProtoChainSliceOwn SignalProtocolErrorAnyOwn RustVecVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ProtoChainCloneBounded
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat
  ofNat64_add_one_ne_zero reloc_protoChain)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs
  mdp_wp_abi_1 mdp_envs_rhs mdp_blk565_drop_record_and_exit
  mdp_wpBlock_elimBupd_of_pures_load
  ab_add ab0_bound u_split u_split_ab u_merge u_merge_ab u_reclaim8 sepImp_mp_swap
  split_ptsTo_word32 split_tail40_for_exit forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  MdpArgsBlock Words96At Words104At ptsTo_eq_words104 pksm_peek_msgVer)

public section

/-! ## 1. Shared V5 Helpers (`ctx_to_spatial`, `adrp_add_eq`, symbol address lemmas) -/

theorem ctx_to_spatial {ctx S P : SepProp} [SepPersistent ctx] (h : ctx ⊢ P) :
    (ctx ∗ S) ⊢ (ctx ∗ P ∗ S) :=
  Entails.trans (Entails.of_eq (AtomSep.pers_dup_left ctx S))
    (sepConj_mono_right _ (sepConj_mono_left _ h))

theorem adrp_add_eq (x : BitVec 64) :
    (x &&& 18446744073709547520#64) + (x &&& 4095#64) = x := by
  bv_solve

theorem mdpSymAddr_19 (pl : LinkPlacement) :
    mdpSymAddr pl 19 = pl.symAddr maxLogLevelFilterSym := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_sym_zero _ _ _

theorem mdpSymAddr_37 (pl : LinkPlacement) :
    mdpSymAddr pl 37 = pl.atomAddr handshakeChainCloneAtom.id := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

theorem u_reclaim16 (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  forget_ptsTo_len (p := p) (bs := leBytes128 v) (n := 16) (by simp)

theorem u_reclaim4 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo_len (p := p) (bs := leBytes32 v) (n := 4) (by simp)

local instance instMdpElimBupdBlk244 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 244 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 264#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk306 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 306 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 240#64, []), (.bin .add .w64, [4, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk273 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 273 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 496#64, []), (.bin .add .w64, [8, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk270 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 270 args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := MidProg.empty)
    (ext := mdpEnvCtx pl ctx m pops sops) (cfg := { tlsBase := 0#64 })
    (fn := cliHsMsgDecryptPrekey_l1) (ab := ab) (post := retPost) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) (fuel := 16) (blkId := 270) (args := args) (by decide +kernel)⟩

theorem mdp_wpOps_elimBupd_pures {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (hk : ∀ env, AtomSep.IPM.ElimBupd (k env))
    (pures : List (CorePureOp × List VarId)) (env : List Val) :
    AtomSep.IPM.ElimBupd (mdpWpOps pl ctx m pops sops ab (pures.map fun p => .pure p.1 p.2) env k) := by
  induction pures generalizing env with
  | nil => exact hk env
  | cons p ps ih =>
    rw [List.map_cons]
    dsimp only [mdpWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]
        change AtomSep.IPM.ElimBupd (emp ∗ _)
        rw [emp_sepConj]
        exact ih _
      · simp only [hd]
        exact ih _
    | _ => exact ih _

local instance instMdpElimBupdBlk269 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 269 args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  change (|==> wpBlockTerm A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 269 args) ⊢
    wpBlockTerm A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 269 args
  rw [wpBlockTerm_eq_step A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 269 args]
  have hBlk : cliHsMsgDecryptPrekey_l1.blocks[269]? = some
      { params := List.replicate 10 (.int .w64),
        ops := ([(.bin .sub .w64, [2, 3]), (.const .w64 0#64, []), (.cmp .slt .w64, [1, 0]),
          (.cmp .eq .w64, [2, 1]), (.cmp .uge .w64, [6, 7]), (.ovf .subS .w64, [7, 8])].map fun p => .pure p.1 p.2),
        term := Term.condBr 2 273 [14, 13, 12, 11, 10, 9, 8, 6] 270 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6] } := rfl
  dsimp only [wpBlockStep]; rw [hBlk]; dsimp only
  have hLeak : A.emitLeak .erased (.blockEntry 269) = emp := rfl
  rw [hLeak]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _
  rw [emp_sepConj]
  refine (mdp_wpOps_elimBupd_pures (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops) (ab := ab) (fun env' => ?_) _ _).elim_bupd
  dsimp only [wpTerm]
  have hL2 : A.emitLeak .erased (.branch 269 (envGet env' 2).asBool) = emp := rfl
  rw [hL2]
  change AtomSep.IPM.ElimBupd (emp ∗ _)
  rw [emp_sepConj]
  split
  · exact instMdpElimBupdBlk273 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)
  · exact instMdpElimBupdBlk270 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)

theorem ptsTo_48_split_128x3 (p : BitVec 64) (w0 : BitVec 64) {tail40 : List (BitVec 8)}
    (ht40 : tail40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail40) =
    (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ tail40) 0) ∗
     ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 16) 0) ∗
     ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 32) 0)) := by
  have hm48 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail40) (by simp [ht40])).symm
  dsimp only [ptsToU64]
  rw [show p + 8#64 = p + BitVec.ofNat 64 (leBytes64 w0).length from rfl, hm48,
      split_ptsTo_word128 p (n := 32) (by simp [ht40]),
      split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [ht40]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [ht40]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ tail40))) = [] by simp [ht40],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_48_to_exit_layout (p : BitVec 64) (w0 : BitVec 64) {tail40 : List (BitVec 8)}
    (ht40 : tail40.length = 40) :
    (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ tail40) 0) ∗
     ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 16) 0) ∗
     ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 32) 0)) =
    (ptsToU64 p .full w0 ∗
     ptsToU32 (p + 8#64) .full (word32OfBytesLE tail40 0) ∗
     ptsToU128 (p + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
     ptsToU128 (p + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
     ptsToU32 (p + 44#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  rw [← ptsTo_48_split_128x3 p w0 ht40, split_tail40_for_exit (p + 8#64) ht40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem tail40_drop4_of_parts (p : BitVec 64) {tail40 : List (BitVec 8)} (ht40 : tail40.length = 40) :
    (ptsToU128 p .full (word128OfBytesLE (tail40.drop 4) 0) ∗
     ptsToU128 (p + 16#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
     ptsToU32 (p + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
    ptsTo p .full (tail40.drop 4) := by
  have hlen36 : (tail40.drop 4).length = 36 := by simp [ht40]
  rw [split_ptsTo_word128 p (n := 20) hlen36,
      split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [ht40]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [ht40]),
      show (((tail40.drop 4).drop 16).drop 16).drop 4 = [] by simp [ht40],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. `b247` (`+0x1774`) `process_prekey_impl` `Err` Forwarder (`b247 → b252 → b565`) -/

theorem mdp_err_from_b247 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (ha : MdpArgsValid a) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToUninit (ab 0 + 0xaa0#64) 48 ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
       ptsToUninit (a.futPtr + 0x250#64) 48 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (ab 0 + 0x380#64) 36 ∗
       ptsToUninit (ab 0 + 0xaa0#64) 48 ∗
       m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 247
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.pollSretPtr] := by
  ipm enter as [hctx, hsret, hrec, hspe, hst, hu380, huaa0, hheap, hret]
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  ipm have hspe' consuming [hspe] by relocHead_speAny m.Block (a.futPtr + 0x250#64) a.pollSretPtr hsret48
  ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0, ht40_pts, hspe_wand⟩ from hyp hspe'
  rcases hspe_p with ⟨_, ht40⟩
  ipm have [hctx, hlog, hrec] consuming [hctx, hrec] by ctx_to_spatial E.hproto.maxLogOff
  ipm have hlog' consuming [hlog] by
    Entails.of_eq (by
      dsimp only [MaxLogOffCtx]; rw [← mdpSymAddr_19 pl]; rfl :
      MaxLogOffCtx pl = ptsToU64
        ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
          (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 19) .discarded 0#64)
  ipm have [hs0, hs1, hs2] consuming [hw0, ht40_pts] by
    Entails.of_eq (ptsTo_48_split_128x3 (a.futPtr + 0x250#64) w0 ht40)
  ipm have [ha0, ha12] consuming [huaa0] by u_split_ab (ab 0) 0xaa0 16 32 0xab0
  ipm have [ha1, ha2] consuming [ha12] by u_split_ab (ab 0) 0xab0 16 16 0xac0
  ipm have [h380, h390_20] consuming [hu380] by u_split_ab (ab 0) 0x380 16 20 0x390
  ipm have [h390, h3a0] consuming [h390_20] by u_split_ab (ab 0) 0x390 16 4 0x3a0
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
  ipm have [hd0, hd8, hd12, hd28, hd44] consuming [H11, H1, H] by
    Entails.of_eq (by
      have h := ptsTo_48_to_exit_layout (ab 0 + 2720#64) w0 ht40
      dsimp only [ptsToU128] at h
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h)
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
  ipm have htail36 consuming [H11, H1, H] by
    Entails.of_eq (by
      have h1 := tail40_drop4_of_parts (ab 0 + 896#64) ht40
      dsimp only [ptsToU128, ptsToU32] at h1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 ⊢
      exact h1)
  ipm goal apply by
    mdp_blk565_drop_record_and_exit E ab retPost tailPost a.futPtr a.pollSretPtr w0
      (BitVec.zeroExtend 64 (word32OfBytesLE tail40 0)) prev curr pa sa ht40 (by bv_solve)
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hst]; · ipm goal exact hst
  ipm goal split left [htail36]; · ipm goal exact htail36
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hex
  ipm have [hurec, hsrw0, hsrt40, hst1, htl36, hheap'] from hyp hex
  -- Reclaim source 48B (futPtr + 0x250), temp 48B (ab 0 + 0xaa0), and temp 36B (ab 0 + 0x380)
  ipm update hu_s0 consuming [hs0] by u_reclaim16 _ _
  ipm update hu_s1 consuming [hs1] by u_reclaim16 _ _
  ipm update hu_s2 consuming [hs2] by u_reclaim16 _ _
  ipm have hu_s01 consuming [hu_s0, hu_s1] by u_merge (p := a.futPtr + 592#64) (q := (a.futPtr + 592#64) + 16#64) (m := 16) (n := 16) (k := 32) rfl rfl
  ipm have hu_s48 consuming [hu_s01, hu_s2] by u_merge (p := a.futPtr + 592#64) (q := (a.futPtr + 592#64) + 32#64) (m := 32) (n := 16) (k := 48) rfl rfl
  ipm update hu_d0 consuming [hd0] by u_reclaim8 _ _
  ipm update hu_d8 consuming [hd8] by u_reclaim4 _ _
  ipm update hu_d12 consuming [hd12] by u_reclaim16 _ _
  ipm update hu_d28 consuming [hd28] by u_reclaim16 _ _
  ipm update hu_d44 consuming [hd44] by u_reclaim4 _ _
  ipm have hu_d12' consuming [hu_d0, hu_d8] by u_merge (p := ab 0 + 2720#64) (q := ab 0 + 2728#64) (m := 8) (n := 4) (k := 12) rfl (by bv_omega)
  ipm have hu_d28' consuming [hu_d12', hu_d12] by u_merge (p := ab 0 + 2720#64) (q := ab 0 + 2732#64) (m := 12) (n := 16) (k := 28) rfl (by bv_omega)
  ipm have hu_d44' consuming [hu_d28', hu_d28] by u_merge (p := ab 0 + 2720#64) (q := ab 0 + 2748#64) (m := 28) (n := 16) (k := 44) rfl (by bv_omega)
  ipm have hu_d48 consuming [hu_d44', hu_d44] by u_merge (p := ab 0 + 2720#64) (q := ab 0 + 2764#64) (m := 44) (n := 4) (k := 48) rfl (by bv_omega)
  ipm update hu_t36 consuming [htl36] by forget_ptsTo_len (bs := tail40.drop 4) (n := 36) (h := by simp [ht40])
  ipm have hpoll consuming [hsrw0, hsrt40, hspe_wand] by
    Entails.trans
      (by sep_perm :
        (ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40 ∗
          ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block a.pollSretPtr .full)) ⊢
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) ∗
          ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block a.pollSretPtr .full)))
      (sepImp_mp_swap (ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) _)
  ipm goal apply hyp hret
  dsimp only [PollReadyVecResultOwn]
  ipm frame

/-! ## 3. `b243` (`+0x16b4`) Frame Setup (`b243 → b244` on `some sd`, `b243 → b306` on `none`) -/

theorem mdp_setup_b243_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {pko20 : List (BitVec 8)}
    {v21 v22 : BitVec 64} (hpko : pko20.length = 20) :
    (MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0 + 0x58#64) 24 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0xa8#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 4 ∗
     ptsToUninit (ab 0 + 0xc0#64) 8 ∗
     ptsToUninit (ab 0 + 0x3b0#64) 8 ∗
     ptsToUninit (ab 0 + 0x3bc#64) 1 ∗
     ptsToUninit (ab 0 + 0x3c0#64) 48 ∗
     ((MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
       ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
       ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗
       ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
       ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
       ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
       ptsToU32 (ab 0 + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
       ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
       ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
       ptsToU64 (ab 0 + 0x3c0#64) .full (ab 0 + 0x3bc#64) ∗
       ptsToU64 (ab 0 + 0x3c8#64) .full a.ctPtr ∗
       ptsToU64 (ab 0 + 0x3d0#64) .full (ab 0 + 0x3b0#64) ∗
       ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
       ptsToU64 (ab 0 + 0x3e8#64) .full 0#64) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 244
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (ab 0 + 3216#64), .int .w64 v21])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22,
       .int .w64 a.pollSretPtr] := by
  ipm enter as [hargs, hrec, hpko_src, hpko_dst, hpm, hu58, hu88, hua8, hub8, huc0, hu3b0, hu3bc, hu3c0, hk]
  have hpko_sp : ptsTo (a.futPtr + 0x258#64) .full pko20 =
      (ptsToU128 (a.futPtr + 0x258#64) .full (word128OfBytesLE pko20 0) ∗
       ptsToU32 (a.futPtr + 0x268#64) .full (word32OfBytesLE (pko20.drop 16) 0)) := by
    rw [split_ptsTo_word128 (a.futPtr + 0x258#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x258#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpko_re : (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
      ptsToU32 (a.futPtr + 0x2a8#64) .full (word32OfBytesLE (pko20.drop 16) 0)) =
      ptsTo (a.futPtr + 0x298#64) .full pko20 := by
    rw [split_ptsTo_word128 (a.futPtr + 0x298#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x298#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [hpko_s0, hpko_s1] consuming [hpko_src] by Entails.of_eq hpko_sp
  ipm have [hpko_d0, hpko_d1] consuming [hpko_dst] by u_split_ab a.futPtr 0x298 16 4 0x2a8
  ipm have [hu58a, hu60_16] consuming [hu58] by u_split_ab (ab 0) 0x58 8 16 0x60
  ipm have [hu60, hu68] consuming [hu60_16] by u_split_ab (ab 0) 0x60 8 8 0x68
  ipm have [hu3c0a, hu3c8_40] consuming [hu3c0] by u_split_ab (ab 0) 0x3c0 8 40 0x3c8
  ipm have [hu3c8, hu3d0_32] consuming [hu3c8_40] by u_split_ab (ab 0) 0x3c8 8 32 0x3d0
  ipm have [hu3d0, hu3d8_24] consuming [hu3d0_32] by u_split_ab (ab 0) 0x3d0 8 24 0x3d8
  ipm have [hu3d8, hu3e0_16] consuming [hu3d8_24] by u_split_ab (ab 0) 0x3d8 8 16 0x3e0
  ipm have [hu3e0, hu3e8] consuming [hu3e0_16] by u_split_ab (ab 0) 0x3e0 8 8 0x3e8
  -- Unpack MdpArgsBlock, SessionRecordRawOwn (curr = some sd), PreKeySignalMessageOwn
  dsimp only [MdpArgsBlock] at *
  ipm have [ha_ct, ha_rem, ha_loc, ha_rest] from hyp hargs
  ipm have ha_loc' consuming [ha_loc] by
    Entails.of_eq (by rw [show (a.futPtr + 0x70#64) + 16#64 = a.futPtr + 128#64 by bv_omega] :
      ptsToU64 ((a.futPtr + 0x70#64) + 16#64) .full a.localAddrPtr = ptsToU64 (a.futPtr + 128#64) .full a.localAddrPtr)
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn] at *
  ipm have ⟨pure hrec368, hprev, hcurr⟩ from hyp hrec
  ipm have hcurr' consuming [hcurr] by
    Entails.of_eq (by rw [show (a.futPtr + 0xe0#64) + 24#64 = a.futPtr + 0xf8#64 by bv_omega] :
      SessionStructureOwn m.Block ((a.futPtr + 0xe0#64) + 24#64) .full sd =
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)
  ipm have hss_pk consuming [hcurr'] by sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd
  ipm have ⟨pure cap0, pure RestSS, pure hcap63, hcap_pts, hrest_ss, hss_wand⟩ from hyp hss_pk
  ipm have hpm_pk consuming [hpm] by pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs
  ipm have [hver_pts, hpm_wand] from hyp hpm_pk
  v5_ipm_do prog_steps_block
  have hne : (BitVec.ofNat 64 cap0 + 1#64 == 0#64) = false := ofNat64_add_one_ne_zero hcap63
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Re-pack pko_src (uninit), pko_dst (ptsTo), SessionRecordRawOwn, PreKeySignalMessageOwn
  ipm update hu_s0 consuming [hpko_s0] by u_reclaim16 _ _
  ipm update hu_s1 consuming [hpko_s1] by u_reclaim4 _ _
  ipm have hu_pko consuming [hu_s0, hu_s1] by
    u_merge_ab a.futPtr 0x258 16 4 0x268
  ipm have hss_back consuming [hcap_pts, hrest_ss, hss_wand] by
    Entails.trans (by sep_perm :
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
      ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)))
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) _)
  ipm have hrec_back consuming [hprev, hss_back] by
    Entails.of_eq (by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [pure_eq_emp hrec368, emp_sepConj, show (a.futPtr + 0xe0#64) + 24#64 = a.futPtr + 0xf8#64 by bv_omega] :
      (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) =
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd))
  ipm have hpm_back consuming [hver_pts, hpm_wand] by
    sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion) _
  have hmsgv_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 pm.message.messageVersion) = pm.message.messageVersion.zeroExtend 32 := by bv_solve
  dsimp only [mdpWpBlock] at *
  ipm goal apply hyp hk
  ipm exit
  dsimp only [Val.encodeLE, Val.asInt, Val.as128, MdpArgsBlock, SessionRecordRawOwn, OptSessionStructureOwn, ptsToU8, ptsToU32, ptsToU64, ptsToU128]
  rw [← hpko_re, pure_eq_emp hrec368, emp_sepConj]
  dsimp only [ptsToU128, ptsToU32]
  simp only [hmsgv_eq, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

theorem mdp_setup_b243_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {prev : List (List (BitVec 8))} {pko20 : List (BitVec 8)}
    {v21 v22 : BitVec 64} (hpko : pko20.length = 20) :
    (MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev none ∗
     ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0 + 0x58#64) 24 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0xa8#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 4 ∗
     ptsToUninit (ab 0 + 0xc0#64) 8 ∗
     ptsToUninit (ab 0 + 0x3b0#64) 8 ∗
     ptsToUninit (ab 0 + 0x3bc#64) 1 ∗
     ptsToUninit (ab 0 + 0x3c0#64) 48 ∗
     ((MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev none ∗
       ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
       ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗
       ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
       ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
       ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
       ptsToU32 (ab 0 + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
       ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
       ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
       ptsToU64 (ab 0 + 0x3c0#64) .full (ab 0 + 0x3bc#64) ∗
       ptsToU64 (ab 0 + 0x3c8#64) .full a.ctPtr ∗
       ptsToU64 (ab 0 + 0x3d0#64) .full (ab 0 + 0x3b0#64) ∗
       ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
       ptsToU64 (ab 0 + 0x3e8#64) .full 0#64) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 306
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v22])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22,
       .int .w64 a.pollSretPtr] := by
  ipm enter as [hargs, hrec, hpko_src, hpko_dst, hpm, hu58, hu88, hua8, hub8, huc0, hu3b0, hu3bc, hu3c0, hk]
  have hpko_sp : ptsTo (a.futPtr + 0x258#64) .full pko20 =
      (ptsToU128 (a.futPtr + 0x258#64) .full (word128OfBytesLE pko20 0) ∗
       ptsToU32 (a.futPtr + 0x268#64) .full (word32OfBytesLE (pko20.drop 16) 0)) := by
    rw [split_ptsTo_word128 (a.futPtr + 0x258#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x258#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpko_re : (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
      ptsToU32 (a.futPtr + 0x2a8#64) .full (word32OfBytesLE (pko20.drop 16) 0)) =
      ptsTo (a.futPtr + 0x298#64) .full pko20 := by
    rw [split_ptsTo_word128 (a.futPtr + 0x298#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x298#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [hpko_s0, hpko_s1] consuming [hpko_src] by Entails.of_eq hpko_sp
  ipm have [hpko_d0, hpko_d1] consuming [hpko_dst] by u_split_ab a.futPtr 0x298 16 4 0x2a8
  ipm have [hu58a, hu60_16] consuming [hu58] by u_split_ab (ab 0) 0x58 8 16 0x60
  ipm have [hu60, hu68] consuming [hu60_16] by u_split_ab (ab 0) 0x60 8 8 0x68
  ipm have [hu3c0a, hu3c8_40] consuming [hu3c0] by u_split_ab (ab 0) 0x3c0 8 40 0x3c8
  ipm have [hu3c8, hu3d0_32] consuming [hu3c8_40] by u_split_ab (ab 0) 0x3c8 8 32 0x3d0
  ipm have [hu3d0, hu3d8_24] consuming [hu3d0_32] by u_split_ab (ab 0) 0x3d0 8 24 0x3d8
  ipm have [hu3d8, hu3e0_16] consuming [hu3d8_24] by u_split_ab (ab 0) 0x3d8 8 16 0x3e0
  ipm have [hu3e0, hu3e8] consuming [hu3e0_16] by u_split_ab (ab 0) 0x3e0 8 8 0x3e8
  dsimp only [MdpArgsBlock] at *
  ipm have [ha_ct, ha_rem, ha_loc, ha_rest] from hyp hargs
  ipm have ha_loc' consuming [ha_loc] by
    Entails.of_eq (by rw [show (a.futPtr + 0x70#64) + 16#64 = a.futPtr + 128#64 by bv_omega] :
      ptsToU64 ((a.futPtr + 0x70#64) + 16#64) .full a.localAddrPtr = ptsToU64 (a.futPtr + 128#64) .full a.localAddrPtr)
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn] at *
  ipm have ⟨pure hrec368, hprev, hcurr⟩ from hyp hrec
  ipm have ⟨pure t336, pure hcurr_p, hcap_pts, ht336⟩ from hyp hcurr
  rcases hcurr_p with ⟨h248_344, ht336_len⟩
  ipm have hcap_pts' consuming [hcap_pts] by
    Entails.of_eq (by rw [show (a.futPtr + 0xe0#64) + 24#64 = a.futPtr + 248#64 by bv_omega] :
      ptsToU64 ((a.futPtr + 0xe0#64) + 24#64) .full vecNoneNicheWord = ptsToU64 (a.futPtr + 248#64) .full vecNoneNicheWord)
  ipm have hpm_pk consuming [hpm] by pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs
  ipm have [hver_pts, hpm_wand] from hyp hpm_pk
  v5_ipm_do prog_steps_block
  simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
  ipm update hu_s0 consuming [hpko_s0] by u_reclaim16 _ _
  ipm update hu_s1 consuming [hpko_s1] by u_reclaim4 _ _
  ipm have hu_pko consuming [hu_s0, hu_s1] by u_merge_ab a.futPtr 0x258 16 4 0x268
  ipm have hcurr_back consuming [hcap_pts', ht336] by
    Entails.trans (by
      rw [show (a.futPtr + 224#64) + 24#64 = a.futPtr + 248#64 by bv_omega,
          show (a.futPtr + 248#64) + 8#64 = a.futPtr + 256#64 by bv_omega]
      exact Entails.rfl :
      (ptsToU64 (a.futPtr + 248#64) .full vecNoneNicheWord ∗
        ptsTo (((a.futPtr + 0xe0#64) + 24#64) + 8#64) .full t336) ⊢
      (ptsToU64 ((a.futPtr + 0xe0#64) + 24#64) .full vecNoneNicheWord ∗
        ptsTo (((a.futPtr + 0xe0#64) + 24#64) + 8#64) .full t336))
      (Entails.trans (pure_sepConj_intro_left ⟨h248_344, ht336_len⟩ Entails.rfl)
        (sepExists_intro (Φ := fun tail : List (BitVec 8) =>
          ⌜((a.futPtr + 0xe0#64) + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ tail.length = 336⌝ ∗
          ptsToU64 ((a.futPtr + 0xe0#64) + 24#64) .full vecNoneNicheWord ∗
          ptsTo (((a.futPtr + 0xe0#64) + 24#64) + 8#64) .full tail) t336))
  ipm have hpm_back consuming [hver_pts, hpm_wand] by
    sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion) _
  have hmsgv_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 pm.message.messageVersion) = pm.message.messageVersion.zeroExtend 32 := by bv_solve
  dsimp only [mdpWpBlock] at *
  ipm goal apply hyp hk
  ipm exit
  dsimp only [Val.encodeLE, Val.asInt, Val.as128, MdpArgsBlock, SessionRecordRawOwn, OptSessionStructureOwn, ptsToU8, ptsToU32, ptsToU64, ptsToU128]
  rw [← hpko_re, pure_eq_emp hrec368, emp_sepConj]
  dsimp only [ptsToU128, ptsToU32]
  simp only [hmsgv_eq, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

/-! ## 4. `b269` (`+0x19c0`) `receiver_chains` Clone Loop (`b269 → b270 → b271/b273`) -/

set_option maxHeartbeats 600000 in
theorem mdp_clone_receiver_loop {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    {sp0 : BitVec 64} (ab : AllocaId → BitVec 64) (hab : MdpHab sp0 ab) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (outBase totLenBv : BitVec 64) (totBytes : Nat)
    (htot64 : totBytes < 2 ^ 64) (chs : List ProtoChainData) :
    ∀ (ch : ProtoChainData) (doneBytes : Nat) (srcPtr : BitVec 64) (pa sa : Nat),
      doneBytes + 104 * (ch :: chs).length = totBytes →
      (outBase + BitVec.ofNat 64 doneBytes).toNat + 104 * (ch :: chs).length ≤ 2 ^ 64 →
      (∀ c ∈ ch :: chs, ProtoChainCloneBounded c) →
      amortizedChainSliceClonePhys (ch :: chs) ≤ pa →
      amortizedChainSliceCloneSlots (ch :: chs) ≤ sa →
      (ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
       ProtoChainSliceOwn m.Block srcPtr .full (ch :: chs) ∗
       ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) (104 * (ch :: chs).length) ∗
       PoolHeap pa sa ∗
       ((ptsToUninit (ab 0 + 0x3f0#64) 104 ∗
         ProtoChainSliceOwn m.Block srcPtr .full (ch :: chs) ∗
         ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full (ch :: chs) ∗
         PoolHeap (pa - amortizedChainSliceClonePhys (ch :: chs))
                  (sa - amortizedChainSliceCloneSlots (ch :: chs))) -∗
         mdpWpBlock pl ctx m pops sops ab retPost tailPost 273
           [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
            .int .w64 totLenBv, .int .w64 (ab 0 + 3216#64), .int .w64 (BitVec.ofNat 64 totBytes),
            .int .w64 (BitVec.ofNat 64 totBytes), .int .w64 outBase])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 269
        [.int .w64 srcPtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
         .int .w64 (ab 0 + 0x220#64), .int .w64 totLenBv, .int .w64 (ab 0 + 3216#64),
         .int .w64 (BitVec.ofNat 64 doneBytes), .int .w64 (BitVec.ofNat 64 totBytes),
         .int .w64 (BitVec.ofNat 64 (ch :: chs).length), .int .w64 outBase] := by
  induction chs with
  | nil =>
    intro ch doneBytes srcPtr pa sa htot hout_bnd hall hpa hsa
    ipm enter as [hu3f0, hsrc, hout, hhp, hk]
    have hch_b : ProtoChainCloneBounded ch := hall ch (.head _)
    have h3f0_104 : (ab 0 + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 :=
      ab0_bound hab (off := 0x3f0) (len := 104) (by omega)
    have hdone_lt : doneBytes < 2 ^ 64 := by simp at htot; omega
    have hne_done : (BitVec.ofNat 64 totBytes - BitVec.ofNat 64 doneBytes == 0#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hEq
      have hEq2 : BitVec.ofNat 64 totBytes = BitVec.ofNat 64 doneBytes := by
        have h := congrArg (· + BitVec.ofNat 64 doneBytes) hEq
        simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h
        exact h
      have ht := congrArg BitVec.toNat hEq2
      rw [ofNat64_toNat htot64, ofNat64_toNat hdone_lt] at ht
      simp at htot; omega
    dsimp only [amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
    rw [Nat.add_zero] at hpa hsa ⊢
    ipm have hsrc1 consuming [hsrc] by
      Entails.of_eq (by dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp] :
        ProtoChainSliceOwn m.Block srcPtr .full [ch] = ProtoChainOwn m.Block srcPtr .full ch)
    ipm have hout1 consuming [hout] by
      Entails.of_eq (rfl : ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) (104 * [ch].length) =
        ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) 104)
    v5_ipm_do prog_steps_block
    rw [hne_done]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b270 up to call 37 (chain clone)
    v5_ipm_do (prog_enter; prog_steps)
    ipm goal apply by
      mdp_wp_abi_1 37 14 2 (xs := [ab 0 + 1008#64, srcPtr])
        (abi := amortizedProtoChainCloneSpec PoolHeap m.Block m.Block (ab 0 + 1008#64) srcPtr .full ch pa sa m.mallocStackNeed)
        (by dsimp only [amortizedProtoChainCloneSpec, mdpMcs]; omega)
        (hpool.chain_clone_ok m.Block (ab 0 + 1008#64) srcPtr .full ch pa sa)
        (mdpSymAddr_37 pl) (by decide +kernel) (by rfl) (by rfl)
        (fun _ => rfl) (fun _ _ => rfl)
    ipm goal split left [hu3f0, hsrc1, hhp]
    · dsimp only [amortizedProtoChainCloneSpec, mdpRegsOfGprs]
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, h3f0_104, hch_b, hpa, hsa⟩
      · ipm frame
    · ipm intro pure r0; ipm intro hcl
      dsimp only [amortizedProtoChainCloneSpec] at *
      ipm have [hcl_dst, hsrc_back, hhp'] from hyp hcl
      -- Unpack cloned ProtoChainOwn into Words104At for the 104-byte memcpy loop body
      ipm have hcl_raw consuming [hcl_dst] by
        reloc_protoChain m.Block .full ch (ab 0 + 1008#64) (outBase + BitVec.ofNat 64 doneBytes) (by simpa using hout_bnd)
      ipm have ⟨pure bs104, pure hbs104, hbytes, hrepack⟩ from hyp hcl_raw
      ipm have [[hw0, hw1, hw2, hw3, hw4, hw5], hw6] consuming [hbytes] by
        Entails.of_eq (by
          have h := ptsTo_eq_words104 (ab 0 + 1008#64) hbs104
          dsimp only [Words104At, Words96At] at h
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
          exact h)
      ipm have [ho0, ho_rest1] consuming [hout1] by u_split (p := outBase + BitVec.ofNat 64 doneBytes) (m := 16) (n := 88) (k := 104) rfl rfl
      ipm have [ho1, ho_rest2] consuming [ho_rest1] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 16 16 72 32
      ipm have [ho2, ho_rest3] consuming [ho_rest2] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 32 16 56 48
      ipm have [ho3, ho_rest4] consuming [ho_rest3] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 48 16 40 64
      ipm have [ho4, ho_rest5] consuming [ho_rest4] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 64 16 24 80
      ipm have [ho5, ho6] consuming [ho_rest5] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 80 16 8 96
      v5_ipm_do (dsimp only [mdpWpOps]; prog_steps)
      simp only [show (BitVec.ofNat 64 [ch].length - 1#64 != 0#64) = false by simp only [List.length_singleton]; decide, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
      -- Reassemble outBase + doneBytes as ProtoChainOwn and reclaim ab 0 + 1008 as 104B uninit
      ipm have hout_bytes consuming [H111, H11, H, H11111, H1111, H111111, H1] by
        Entails.trans (by dsimp only [Words104At, Words96At, ptsToU128, ptsToU64]; sep_perm :
          (ptsTo (outBase + BitVec.ofNat 64 doneBytes) .full (leBytes128 (word128OfBytesLE (List.take 96 bs104) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 16#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 32 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 48#64) .full (leBytes128 (word128OfBytesLE (List.drop 48 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 64#64) .full (leBytes128 (word128OfBytesLE (List.drop 64 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 80#64) .full (leBytes128 (word128OfBytesLE (List.drop 80 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 96#64) .full (leBytes64 (word64OfBytesLE (List.drop 96 bs104) 0))) ⊢
          Words104At (outBase + BitVec.ofNat 64 doneBytes) bs104)
          (Entails.of_eq (ptsTo_eq_words104 (outBase + BitVec.ofNat 64 doneBytes) hbs104).symm)
      ipm have hout_chain consuming [hout_bytes, hrepack] by
        sepImp_mp_swap (ptsTo (outBase + BitVec.ofNat 64 doneBytes) .full bs104) _
      ipm update hu0 consuming [hw0] by u_reclaim16 _ _
      ipm update hu1 consuming [hw1] by u_reclaim16 _ _
      ipm update hu2 consuming [hw2] by u_reclaim16 _ _
      ipm update hu3 consuming [hw3] by u_reclaim16 _ _
      ipm update hu4 consuming [hw4] by u_reclaim16 _ _
      ipm update hu5 consuming [hw5] by u_reclaim16 _ _
      ipm update hu6 consuming [hw6] by u_reclaim8 _ _
      ipm have hu01 consuming [hu0, hu1] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1024#64) (m := 16) (n := 16) (k := 32) rfl (by bv_omega)
      ipm have hu02 consuming [hu01, hu2] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1040#64) (m := 32) (n := 16) (k := 48) rfl (by bv_omega)
      ipm have hu03 consuming [hu02, hu3] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1056#64) (m := 48) (n := 16) (k := 64) rfl (by bv_omega)
      ipm have hu04 consuming [hu03, hu4] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1072#64) (m := 64) (n := 16) (k := 80) rfl (by bv_omega)
      ipm have hu05 consuming [hu04, hu5] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1088#64) (m := 80) (n := 16) (k := 96) rfl (by bv_omega)
      ipm have hu104 consuming [hu05, hu6] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1104#64) (m := 96) (n := 8) (k := 104) rfl (by bv_omega)
      have hdone_eq : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 totBytes := by
        simp at htot; rw [← htot]; bv_omega
      rw [hdone_eq]
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk
      dsimp only [ProtoChainSliceOwn]
      rw [sepConj_emp, sepConj_emp]
      ipm frame
  | cons ch2 rest ih =>
    intro ch doneBytes srcPtr pa sa htot hout_bnd hall hpa hsa
    ipm enter as [hu3f0, hsrc, hout, hhp, hk]
    have hch_b : ProtoChainCloneBounded ch := hall ch (.head _)
    have hrest_b : ∀ c ∈ ch2 :: rest, ProtoChainCloneBounded c := fun c hc => hall c (.tail _ hc)
    have h3f0_104 : (ab 0 + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 :=
      ab0_bound hab (off := 0x3f0) (len := 104) (by omega)
    have hpa_ch : amortizedProtoChainClonePhys ch ≤ pa := by
      dsimp only [amortizedChainSliceClonePhys] at hpa; omega
    have hsa_ch : amortizedProtoChainCloneSlots ch ≤ sa := by
      dsimp only [amortizedChainSliceCloneSlots] at hsa; omega
    have hdone_lt : doneBytes < 2 ^ 64 := by simp at htot; omega
    have hne_done : (BitVec.ofNat 64 totBytes - BitVec.ofNat 64 doneBytes == 0#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hEq
      have hEq2 : BitVec.ofNat 64 totBytes = BitVec.ofNat 64 doneBytes := by
        have h := congrArg (· + BitVec.ofNat 64 doneBytes) hEq
        simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h
        exact h
      have ht := congrArg BitVec.toNat hEq2
      rw [ofNat64_toNat htot64, ofNat64_toNat hdone_lt] at ht
      simp at htot; omega
    ipm have [hsrc_hd, hsrc_tl] consuming [hsrc] by
      Entails.of_eq (rfl : ProtoChainSliceOwn m.Block srcPtr .full (ch :: ch2 :: rest) =
        ProtoChainOwn m.Block srcPtr .full ch ∗ ProtoChainSliceOwn m.Block (srcPtr + 104#64) .full (ch2 :: rest))
    ipm have [hout_hd, hout_tl] consuming [hout] by
      u_split (p := outBase + BitVec.ofNat 64 doneBytes) (m := 104)
        (n := 104 * (ch2 :: rest).length) (k := 104 * (ch :: ch2 :: rest).length) (by simp; omega) rfl
    v5_ipm_do prog_steps_block
    rw [hne_done]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    ipm goal apply by
      mdp_wp_abi_1 37 14 2 (xs := [ab 0 + 1008#64, srcPtr])
        (abi := amortizedProtoChainCloneSpec PoolHeap m.Block m.Block (ab 0 + 1008#64) srcPtr .full ch pa sa m.mallocStackNeed)
        (by dsimp only [amortizedProtoChainCloneSpec, mdpMcs]; omega)
        (hpool.chain_clone_ok m.Block (ab 0 + 1008#64) srcPtr .full ch pa sa)
        (mdpSymAddr_37 pl) (by decide +kernel) (by rfl) (by rfl)
        (fun _ => rfl) (fun _ _ => rfl)
    ipm goal split left [hu3f0, hsrc_hd, hhp]
    · dsimp only [amortizedProtoChainCloneSpec, mdpRegsOfGprs]
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, h3f0_104, hch_b, hpa_ch, hsa_ch⟩
      · ipm frame
    · ipm intro pure r0; ipm intro hcl
      dsimp only [amortizedProtoChainCloneSpec] at *
      ipm have [hcl_dst, hsrc_back, hhp'] from hyp hcl
      ipm have hcl_raw consuming [hcl_dst] by
        reloc_protoChain m.Block .full ch (ab 0 + 1008#64) (outBase + BitVec.ofNat 64 doneBytes) (by simp only [List.length_cons] at hout_bnd; omega)
      ipm have ⟨pure bs104, pure hbs104, hbytes, hrepack⟩ from hyp hcl_raw
      ipm have [[hw0, hw1, hw2, hw3, hw4, hw5], hw6] consuming [hbytes] by
        Entails.of_eq (by
          have h := ptsTo_eq_words104 (ab 0 + 1008#64) hbs104
          dsimp only [Words104At, Words96At] at h
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
          exact h)
      ipm have [ho0, ho_rest1] consuming [hout_hd] by u_split (p := outBase + BitVec.ofNat 64 doneBytes) (m := 16) (n := 88) (k := 104) rfl rfl
      ipm have [ho1, ho_rest2] consuming [ho_rest1] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 16 16 72 32
      ipm have [ho2, ho_rest3] consuming [ho_rest2] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 32 16 56 48
      ipm have [ho3, ho_rest4] consuming [ho_rest3] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 48 16 40 64
      ipm have [ho4, ho_rest5] consuming [ho_rest4] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 64 16 24 80
      ipm have [ho5, ho6] consuming [ho_rest5] by u_split_ab (outBase + BitVec.ofNat 64 doneBytes) 80 16 8 96
      v5_ipm_do (dsimp only [mdpWpOps]; prog_steps)
      have hcnt_sub : BitVec.ofNat 64 (ch :: ch2 :: rest).length - 1#64 = BitVec.ofNat 64 (ch2 :: rest).length := by
        simp only [List.length_cons]; bv_omega
      have hcnt_nz : (BitVec.ofNat 64 (ch2 :: rest).length != 0#64) = true := by
        apply bne_iff_ne.mpr
        intro hEq
        have ht := congrArg BitVec.toNat hEq
        have hlen_lt : (ch2 :: rest).length < 2 ^ 64 := by simp only [List.length_cons] at htot ⊢; omega
        rw [ofNat64_toNat hlen_lt] at ht; simp at ht
      rw [hcnt_sub, hcnt_nz]; simp only [↓reduceIte]
      dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
      ipm have hout_bytes consuming [H111, H11, H, H11111, H1111, H111111, H1] by
        Entails.trans (by dsimp only [Words104At, Words96At, ptsToU128, ptsToU64]; sep_perm :
          (ptsTo (outBase + BitVec.ofNat 64 doneBytes) .full (leBytes128 (word128OfBytesLE (List.take 96 bs104) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 16#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 32 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 48#64) .full (leBytes128 (word128OfBytesLE (List.drop 48 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 64#64) .full (leBytes128 (word128OfBytesLE (List.drop 64 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 80#64) .full (leBytes128 (word128OfBytesLE (List.drop 80 (List.take 96 bs104)) 0)) ∗
           ptsTo (outBase + BitVec.ofNat 64 doneBytes + 96#64) .full (leBytes64 (word64OfBytesLE (List.drop 96 bs104) 0))) ⊢
          Words104At (outBase + BitVec.ofNat 64 doneBytes) bs104)
          (Entails.of_eq (ptsTo_eq_words104 (outBase + BitVec.ofNat 64 doneBytes) hbs104).symm)
      ipm have hout_chain consuming [hout_bytes, hrepack] by
        sepImp_mp_swap (ptsTo (outBase + BitVec.ofNat 64 doneBytes) .full bs104) _
      ipm update hu0 consuming [hw0] by u_reclaim16 _ _
      ipm update hu1 consuming [hw1] by u_reclaim16 _ _
      ipm update hu2 consuming [hw2] by u_reclaim16 _ _
      ipm update hu3 consuming [hw3] by u_reclaim16 _ _
      ipm update hu4 consuming [hw4] by u_reclaim16 _ _
      ipm update hu5 consuming [hw5] by u_reclaim16 _ _
      ipm update hu6 consuming [hw6] by u_reclaim8 _ _
      ipm have hu01 consuming [hu0, hu1] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1024#64) (m := 16) (n := 16) (k := 32) rfl (by bv_omega)
      ipm have hu02 consuming [hu01, hu2] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1040#64) (m := 32) (n := 16) (k := 48) rfl (by bv_omega)
      ipm have hu03 consuming [hu02, hu3] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1056#64) (m := 48) (n := 16) (k := 64) rfl (by bv_omega)
      ipm have hu04 consuming [hu03, hu4] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1072#64) (m := 64) (n := 16) (k := 80) rfl (by bv_omega)
      ipm have hu05 consuming [hu04, hu5] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1088#64) (m := 80) (n := 16) (k := 96) rfl (by bv_omega)
      ipm have hu104 consuming [hu05, hu6] by u_merge (p := ab 0 + 1008#64) (q := ab 0 + 1104#64) (m := 96) (n := 8) (k := 104) rfl (by bv_omega)
      have hdone_add : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) := by bv_omega
      have hout_add : (outBase + BitVec.ofNat 64 doneBytes) + 104#64 = outBase + BitVec.ofNat 64 (doneBytes + 104) := by
        rw [BitVec.add_assoc, hdone_add]
      ipm have hout_tl' consuming [hout_tl] by
        Entails.of_eq (by rw [hout_add] :
          ptsToUninit ((outBase + BitVec.ofNat 64 doneBytes) + 104#64) (104 * (ch2 :: rest).length) =
          ptsToUninit (outBase + BitVec.ofNat 64 (doneBytes + 104)) (104 * (ch2 :: rest).length))
      rw [hdone_add]
      ipm goal apply by
        ih ch2 (doneBytes + 104) (srcPtr + 104#64)
          (pa - amortizedProtoChainClonePhys ch) (sa - amortizedProtoChainCloneSlots ch)
          (by simp at htot ⊢; omega)
          (by rw [← hout_add]; simp at hout_bnd ⊢; bv_omega)
          hrest_b
          (by dsimp only [amortizedChainSliceClonePhys] at hpa ⊢; omega)
          (by dsimp only [amortizedChainSliceCloneSlots] at hsa ⊢; omega)
      ipm goal split left [hu104]; · ipm goal exact hu104
      ipm goal split left [hsrc_tl]; · ipm goal exact hsrc_tl
      ipm goal split left [hout_tl']; · ipm goal exact hout_tl'
      ipm goal split left [hhp']; · ipm goal exact hhp'
      ipm intro hrec_post
      ipm have [hu3f0', hsrc_tl', hout_tl_out, hhp_out] from hyp hrec_post
      ipm have hout_tl_out' consuming [hout_tl_out] by
        Entails.of_eq (by rw [← hout_add] :
          ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 (doneBytes + 104)) .full (ch2 :: rest) =
          ProtoChainSliceOwn m.Block ((outBase + BitVec.ofNat 64 doneBytes) + 104#64) .full (ch2 :: rest))
      ipm have hhp_final consuming [hhp_out] by
        Entails.of_eq (by
          dsimp only [amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots]
          rw [Nat.sub_sub, Nat.sub_sub] :
          PoolHeap (pa - amortizedProtoChainClonePhys ch - amortizedChainSliceClonePhys (ch2 :: rest))
                   (sa - amortizedProtoChainCloneSlots ch - amortizedChainSliceCloneSlots (ch2 :: rest)) =
          PoolHeap (pa - amortizedChainSliceClonePhys (ch :: ch2 :: rest))
                   (sa - amortizedChainSliceCloneSlots (ch :: ch2 :: rest)))
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk
      dsimp only [ProtoChainSliceOwn]
      ipm frame

end

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
