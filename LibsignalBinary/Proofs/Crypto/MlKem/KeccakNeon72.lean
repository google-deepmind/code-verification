/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedBridges
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlKemV5Keccak2_72_06Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

/-!
# Dual-Lane NEON `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B Inputs) V5 Proof (`KeccakNeon72`)

Proves `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` contracts (`keccak2_72_06_atom_ok` and
`keccak2_72_06_single_atom_ok`) for `keccak2_72_06Atom` on ProofLib V5, discharging the 24-round
`Keccak-f[1600]` loop (`B20`–`B23`) via `KeccakNeonPermute` and the straight-line XOR/squeeze blocks
(`B19`, `B24`) via `KeccakNeonBlockSim` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (AllocaId Val V4Block Op wpFnTerm wpBlockTerm wpOps wpTerm envGetList)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg Arm64Loc Arm64AtomHints arm64V4Arch allocaRes
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers readCallConvArgs
)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlKemV5Keccak2_72_06Decomp (
  mlkemV5Keccak2_72_06_cc mlkemV5Keccak2_72_06_ccTable mlkemV5Keccak2_72_06_hints
  mlkemV5Keccak2_72_06_l1 mlkemV5Keccak2_72_06_atom_ok
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  keccakZeroState keccakF1600 sha3_512List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccakRcAtom KeccakNeonPlacement KeccakNeonLoadedCtx packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  umulh_lsr6_eq_zero_of_lt72 keccakLastBlock keccakLastBlock_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec checkKeccakLoop wpBlockTerm_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes leBytes128_zero_eq leBytes64_zero_eq packDualState_zero
  zeroChunks ptsTo_zeroChunks_eq replicate_split_at pad_pre_strb pad_after_strb_merge
  pad0_split_last pad0_merge_last truncate8_or32_0x80
  evalCmpPred_uge_ofNat_iff single_of_dual_72_06 extract_sha3_512_eq
  ptsTo_to_uninit_exact memcpyFullV4Spec fnSpecAt_memcpy_v4 abiCallOk_absorb_ctx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (
  uninitChunks ptsToUninit_eq_chunks BBase BVal BSemCtx bSlotsProp_append ipm_cut
  checkKeccakBlockOps wpOps_br_of_check wpBlockTerm_ret_of_check
  dualSlotsList scratchSlotsList scratchChain bSlotsProp_scratch_eq
  uninit16SlotsList loopSlotsList blkSlotsList pad1PreSlotsList sqzSlotsList
  ptsTo_packDualState_eq_bSlots loopSlotsProp_eq_bSlots ptsTo_blk_eq_bSlots
  ptsTo_pad1Pre_eq_bSlots ptsToUninit16s_eq_bSlots bSlots_sqz_eq_extract scratchChain_bupd_uninit16
  loopParamsBVal loopExitBVal map_loopParamsBVal map_loopExitBVal
)

/-! ## 1. V5 Environment, Live Veneers, Loop Spec, & Block Sim Checks -/

private def envCtx72 (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.atomAddr keccakRcAtom.id else 0#64
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧
    ∃ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      spec = memcpyFullV4Spec 1 dq dstBs srcBs
  callsInd := fun _ _ _ => False

private theorem atomLiveVeneers_of_allowed (atom : AtomSep.ObjLink.CodeAtom)
    (hints : Arm64AtomHints) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
            decide (r.offset < b.off + b.insnsLen * 4)) then
          allowed.contains r.offset
        else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hmem hkind ⟨b, hb, hnd, hlo, hhi⟩ => ?_
  have h1 := List.all_eq_true.mp hchk r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hlive : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
      decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hlive, ↓reduceIte, List.contains_iff_mem] at h1
  exact hnone r.offset h1

private def spec72 : KeccakLoopSpec := {
  params := [.pass 2, .pass 1, .pass 0, .rcBase, .abOff 624#64,
             .lane 21, .lane 22, .lane 15, .lane 13, .lane 8, .lane 11, .lane 14,
             .lane 0, .lane 7, .lane 23, .lane 24, .lane 20, .lane 10, .lane 19,
             .lane 9, .rcOff, .lane 12, .lane 17, .lane 18, .lane 16, .lane 5]
  slots := [(176#64, none), (192#64, some 1), (208#64, some 6), (224#64, some 2),
            (240#64, none), (256#64, none), (272#64, none), (288#64, none),
            (304#64, some 3), (320#64, none), (336#64, none), (352#64, none),
            (368#64, none), (384#64, some 4)]
  exitArgs := [.pass 2, .pass 1, .pass 0, .abOff 624#64, .lane 0, .lane 7, .lane 5]
}

private theorem spec72_check :
    checkKeccakLoop mlkemV5Keccak2_72_06_l1 20 24 spec72 8 = true := by decide +kernel

private def blk0_72 : V4Block := mlkemV5Keccak2_72_06_l1.blocks[0]'(by decide)
private def blk18_72 : V4Block := mlkemV5Keccak2_72_06_l1.blocks[18]'(by decide)
private def blk19_72 : V4Block := mlkemV5Keccak2_72_06_l1.blocks[19]'(by decide)
private def blk24_72 : V4Block := mlkemV5Keccak2_72_06_l1.blocks[24]'(by decide)

private def b19Env72 : List BVal :=
  [.const8 6#8, .pass 6, .ptr .ab0 480#64, .pass 4, .ptr .ab0 480#64, .const64 144#64,
   .pass 5, .const64 0#64, .ptr .ab0 480#64, .const64 144#64, .pass 4, .pass 7,
   .const64 16#64, .const64 6#64, .pass 5, .const64 0#64, .ptr .ab0 624#64,
   .rcBase, .pass 3, .pass 0, .pass 1]

private def b19Exp72 : List BVal :=
  loopParamsBVal true .rcBase (.const64 0#64) [.pass 0, .pass 1, .ptr .ab0 480#64] spec72.params

private theorem chk72_b19 :
    checkKeccakBlockOps 9 (blk19_72.ops.drop 14) b19Env72
      (dualSlotsList .ab0 0 false ++ blkSlotsList .ab0 400 4 false ++ pad1PreSlotsList .ab0 480 4)
      (scratchSlotsList .ab0 0 11 ++ loopSlotsList spec72.slots true ++
       blkSlotsList .ab0 400 4 false ++ blkSlotsList .ab0 480 4 true)
      [([132, 150, 149, 147, 146, 3, 19, 46, 62, 5, 57, 74, 67, 11, 16, 108,
         21, 49, 77, 12, 59, 106, 54, 9, 0, 27], b19Exp72)] true = true := by decide +kernel

private def b24In72 : List BVal :=
  loopExitBVal .rcBase [.ptr (.pass 0) 0#64, .ptr (.pass 1) 0#64, .ptr .ab0 480#64] spec72.exitArgs

private theorem chk72_b24 :
    checkKeccakBlockOps 9 blk24_72.ops b24In72.reverse
      (loopSlotsList spec72.slots false ++
       uninit16SlotsList (.pass 0) 0 4 ++ uninit16SlotsList (.pass 1) 0 4)
      (scratchSlotsList .ab0 176 14 ++
       sqzSlotsList (.pass 0) 0 4 false ++ sqzSlotsList (.pass 1) 0 4 true)
      [([37], [.ptr .ab0 480#64])] = true := by decide +kernel

/-! ## 2. Stack Splitting & Block Proofs (`B18`, `B19→B20..B23→B24`) -/

private theorem split_uninit_560_b0 (ab0 : BitVec 64) :
    ptsToUninit ab0 560 =
      (ptsToUninit ab0 288 ∗ ptsToUninit (ab0 + 288#64) 16 ∗ ptsToUninit (ab0 + 304#64) 96 ∗
       ptsToUninit (ab0 + 400#64) 72 ∗ ptsToUninit (ab0 + 472#64) 8 ∗
       ptsToUninit (ab0 + 480#64) 72 ∗ ptsToUninit (ab0 + 552#64) 8) := by
  simpa [uninitChunks] using
    ptsToUninit_eq_chunks ab0 0 [288, 16, 96, 72, 8, 72, 8] (by decide) (by decide)

private theorem merge_uninit_560_end (ab0 : BitVec 64) :
    ptsToUninit ab0 560 =
      (ptsToUninit ab0 176 ∗ ptsToUninit (ab0 + 176#64) 224 ∗
       ptsToUninit (ab0 + 400#64) 72 ∗ ptsToUninit (ab0 + 472#64) 8 ∗
       ptsToUninit (ab0 + 480#64) 72 ∗ ptsToUninit (ab0 + 552#64) 8) := by
  simpa [uninitChunks] using
    ptsToUninit_eq_chunks ab0 0 [176, 224, 72, 8, 72, 8] (by decide) (by decide)

private theorem split_uninit_72_pad (ab0 : BitVec 64) (off : Nat) :
    ptsToUninit (ab0 + BitVec.ofNat 64 off) 72 = uninitChunks ab0 off [16, 16, 16, 16, 8] :=
  ptsToUninit_eq_chunks ab0 off [16, 16, 16, 16, 8] (by decide) (by decide)

private theorem merge_zero_72_pad (ab0 : BitVec 64) (off : Nat) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (List.replicate 72 0#8) =
      zeroChunks ab0 off [16, 16, 16, 16, 8] :=
  ptsTo_zeroChunks_eq ab0 off [16, 16, 16, 16, 8] (by decide) (by decide)

private theorem wpOps_call_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (spec : ProofLib.V4.V4CallSpec SepProp) (hCall : envCtx.calls sym cc spec) :
    (spec.pre (envGetList env argVars) ∗
     (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V4.wpOps_cons_call_erased hCall fun retVals => by
    ipm enter as [hk, hpost]; ipm have hk' from hyp hk with [val retVals]
    ipm goal apply hyp hk'; ipm goal exact hpost

private theorem blk18_72_term_eq :
    blk18_72.term = ProofLib.V4.Term.condBr 0 35 [] 19 [129, 128, 126, 125, 124, 89, 79, 36] := rfl

private theorem wpTerm_condBr_false_entails {envCtx : Arm64EnvCtx} {bid tTgt fTgt : ProofLib.V4.BlockId}
    {wpBlk : ProofLib.V4.BlockId → List Val → SepProp} {onRet onPanic : List Val → SepProp}
    {c : ProofLib.V4.VarId} {tArgs fArgs : List ProofLib.V4.VarId} {env : List Val} :
    (⌜(ProofLib.V4.envGet env c).asBool = false⌝ ∗ wpBlk fTgt (envGetList env fArgs)) ⊢
    wpTerm arm64V4Arch .erased envCtx bid wpBlk onRet onPanic
      (ProofLib.V4.Term.condBr c tTgt tArgs fTgt fArgs) env := by
  ipm enter as [pure hCond, hk]
  ipm goal apply by ProofLib.Arm64.V4.wpTerm_condBr_false_erased hCond (Entails.refl _)
  ipm goal exact hk

private theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 ((m + n) % 2 ^ 64) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem wpOps_store_uninit_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {addr : BitVec 64}
    {bs : List (BitVec 8)} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsToUninit addr w.bytes ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧
       Val.encodeLE w (ProofLib.V4.envGet env valVar) = bs⌝ ∗
     (ptsTo addr .full bs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  ipm enter as [hu, pure hp, hk]
  rcases hp with ⟨hAddr, hBs⟩
  subst hBs
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased
    (P := ptsTo addr .full (Val.encodeLE w (ProofLib.V4.envGet env valVar)) -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) hAddr (by
      ipm enter as [hk', hpt]; ipm goal apply hyp hk'; ipm goal exact hpt))
  ipm enter as [_, hu, hk]; ipm frame

private theorem wpOps_store_full_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {addr : BitVec 64}
    {oldBs newBs : List (BitVec 8)} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsTo addr .full oldBs ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧ oldBs.length = w.bytes ∧
       Val.encodeLE w (ProofLib.V4.envGet env valVar) = newBs⌝ ∗
     (ptsTo addr .full newBs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  ipm enter as [hpt, pure hp, hk]
  rcases hp with ⟨hAddr, hLen, hBs⟩
  subst hBs
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_store_full_erased
    (P := ptsTo addr .full (Val.encodeLE w (ProofLib.V4.envGet env valVar)) -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) hAddr hLen (by
      ipm enter as [hk', hpt']; ipm goal apply hyp hk'; ipm goal exact hpt'))
  ipm enter as [_, hpt, hk]; ipm frame

private theorem wpOps_isaRaw_280_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : BitVec 128} {var : ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} :
    (⌜envGetList env [var] = [.v128 v]⌝ ∗
     (∀ₛ v' : BitVec 128, ⌜v'.truncate 64 = v.truncate 64⌝ -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v' :: env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 280 [var] :: rest) env k := by
  ipm enter as [pure hIns, hk]
  ipm exit
  exact ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 hIns fun v' hv' => by
    ipm enter as [_, hk']; ipm have hk'' from hyp hk' with [val v']; ipm goal apply hyp hk''
    ipm goal pure; exact hv'

private theorem wpOps_load_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {v : Val} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsTo addr dq bs ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧ bs.length = w.bytes ∧
       Val.decodeLE w bs = v⌝ ∗
     (ptsTo addr dq bs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  ipm enter as [hpt, pure hp, hk]
  rcases hp with ⟨hAddr, hLen, hVal⟩
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (dq := dq)
    (P := ptsTo addr dq bs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k)
    hAddr hLen hVal (by
      ipm enter as [hk', hpt']; ipm goal apply hyp hk'; ipm goal exact hpt'))
  ipm enter as [_, hpt, hk]; ipm frame

private theorem wpOps_skipPure_entails {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (ops : List Op) (env : List Val) (k : List Val → SepProp) :
    let res := ProofLib.Arm64.V4.evalPurePrefix envCtx.symAddr ab cfg.tlsBase ops env
    wpOps arm64V4Arch .erased envCtx cfg ab onExit res.2 res.1 k ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  ProofLib.Arm64.V4.wpOps_skipPure_erased (Entails.refl _)

local macro "dsimp_pure72" : tactic => `(tactic|
  simp only [ProofLib.Arm64.V4.evalPurePrefix, ProofLib.V4.evalCorePureOp,
    ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64,
    ProofLib.V4.Val.asBool, envGetList, List.map, ProofLib.V4.envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.ofInt_ofNat, ↓reduceDIte])

local macro "step_su16_72" addr:term:arg u:ident z:ipmPat : tactic => `(tactic| (
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure72
  ipm goal apply by wpOps_store_uninit_wand (addr := $addr) (bs := List.replicate 16 0#8)
  ipm goal split left [$u]; · ipm goal exact $u
  ipm goal split left []
  · ipm goal pure
    exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64, bv64_add_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
        BitVec.add_zero],
      leBytes128_zero_eq⟩
  ipm intro $z))

local macro "step_su8_72" addr:term:arg u:ident z:ipmPat : tactic => `(tactic| (
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure72
  ipm goal apply by wpOps_store_uninit_wand (addr := $addr) (bs := List.replicate 8 0#8)
  ipm goal split left [$u]; · ipm goal exact $u
  ipm goal split left []
  · ipm goal pure
    exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64, bv64_add_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
        BitVec.add_zero],
      leBytes64_zero_eq⟩
  ipm intro $z))

private theorem umulh_magic72_lsr6_eq_zero {len : Nat} (hlen : len < 72) :
    BitVec.ofNat ProofLib.V4.W.w64.bits
      ((BitVec.ofNat 64 len).toNat *
        (ProofLib.V4.bvInsertBits 48 16
          (ProofLib.V4.bvInsertBits 32 16
            (ProofLib.V4.bvInsertBits 16 16 58255#64 36408#64) 14563#64) 58254#64).toNat /
       2 ^ ProofLib.V4.W.w64.bits) >>> 6 = 0#64 := by
  have hm : (ProofLib.V4.bvInsertBits 48 16
      (ProofLib.V4.bvInsertBits 32 16
        (ProofLib.V4.bvInsertBits 16 16 58255#64 36408#64) 14563#64) 58254#64).toNat =
      0xe38e38e38e38e38f := by decide
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ProofLib.V4.W.bits,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
  have h1 : len * 16397105843297379215 / 2 ^ 64 < 64 := by
    apply Nat.div_lt_of_lt_mul; omega
  have h2 : len * 16397105843297379215 / 2 ^ 64 % 2 ^ 64 =
      len * 16397105843297379215 / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  rw [h2]; exact Nat.div_eq_of_lt (by omega)

private theorem keccak72_b19_to_end {pl : LinkPlacement}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {dqDesc dq1 : Dfrac} {desc p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt0 : msg0.length < 72) (hlt1 : msg1.length < 72)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64) :
    ((RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
      ptsToUninit out0 64 ∗ ptsToUninit out1 64 ∗
      ptsTo (ab 0) .full (packDualState keccakZeroState keccakZeroState) ∗
      ptsTo (ab 0 + 400#64) .full (keccakLastBlock 72 0x06#8 msg0) ∗
      ptsTo (ab 0 + 480#64) .full (List.replicate 72 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1) ∗
       ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 176#64) 224 ∗
       ptsToUninit (ab 0 + 400#64) 72 ∗ ptsToUninit (ab 0 + 480#64) 72) -∗
      post [.int .w64 (ab 0 + 480#64)])) ⊢
    wpBlockTerm arm64V4Arch .erased (envCtx72 pl) cfg mlkemV5Keccak2_72_06_l1 ab
      (fun r => |==> post r) tailPost onExit 19
      [.int .w64 out1, .int .w64 out0, .int .w64 desc, .int .w64 (pl.atomAddr keccakRcAtom.id),
       .int .w64 (ab 0 + 624#64), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 msg0.length),
       .int .w64 6#64] := by
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk19_72) rfl ?_
  rw [← List.take_append_drop 14 blk19_72.ops,
    ProofLib.V4.wpOps_append arm64V4Arch .erased (envCtx72 pl) cfg ab onExit]
  ipm enter as [[pers hrc, hd2, hm1, ho0, ho1, hz400, hpad0, hpad1], hcont]
  ipm have [hpad1_pre, hpad1_tail] consuming hpad1 by
    Entails.of_eq (replicate_split_at (ab 0 + 480#64) (rateBytes := 72) (remLen := msg1.length)
      (by omega) (by decide))
  ipm exit
  wp_erased_steps
  change _ ⊢ wpOps arm64V4Arch .erased (envCtx72 pl) cfg ab onExit (Op.call 1 1 [5, 0, 3] :: _) _ _
  ipm enter as [pers hrc, [[[[[[[[hd2, hm1], ho0], ho1], hz400], hpad0], hcont], hpad1_pre], hpad1_tail]]
  ipm goal apply by
    wpOps_call_wand (memcpyFullV4Spec 1 dq1 (List.replicate msg1.length 0#8) msg1)
      ⟨rfl, rfl, dq1, List.replicate msg1.length 0#8, msg1, rfl⟩
  ipm goal split left [hpad1_pre, hm1]
  · simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64, BitVec.zero_or,
      show ab 0 + 624#64 - 144#64 = ab 0 + 480#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    ipm goal split left []
    · ipm goal pure
      have hlen_nat : (BitVec.ofNat 64 msg0.length).toNat = msg1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen_eq
      exact ⟨by simp [hlen_nat], by simp [hlen_nat], by simpa [hlen_nat] using hpad1_bnd,
        by simpa [hlen_nat] using hp1_bnd⟩
    · ipm frame
  simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64, BitVec.zero_or,
    show ab 0 + 624#64 - 144#64 = ab 0 + 480#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  ipm intro retVals, [hpad1_msg, hm1, pure hret]
  subst hret
  have hsp1_strb := pad_pre_strb (ab 0 + 480#64) (rateBytes := 72) (remLen := msg1.length) hlt1 (by decide)
  ipm have [hpad1_ds, hpad1_rem] consuming hpad1_tail by Entails.of_eq hsp1_strb
  rw [hlen_eq]; ipm exit
  change _ ⊢ wpOps arm64V4Arch .erased (envCtx72 pl) cfg ab onExit
    ([Op.pure (.bin .add .w64) [2, 12], Op.pure (.trunc .w64 .w8) [12], Op.store .w8 1 0]) _ _
  wp_erased_steps 3
  ipm enter as [hpad1_ds, pers hrc, [[[[[[[[hd2, ho0], ho1], hz400], hpad0], hcont], hpad1_msg], hm1], hpad1_rem]]
  have hm1_strb := pad_after_strb_merge (ab 0 + 480#64) (rateBytes := 72) 0x06#8 msg1 hlt1 (by decide)
  ipm have hpad1_prelast consuming [hpad1_msg, hpad1_ds, hpad1_rem] by Entails.of_eq hm1_strb
  have hsp1_last := pad0_split_last (ab 0 + 480#64) (rateBytes := 72) (by decide) 0x06#8 msg1 hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_last
  ipm have [hpad1_71, hpad1_last] consuming hpad1_prelast by Entails.of_eq hsp1_last
  have hdrop1 : msg1.drop ((msg1.length / 72) * 72) = msg1 := by rw [Nat.div_eq_of_lt hlt1]; simp
  let c19 : BSemCtx := ⟨9, 0x06#8, ab 0, pl.atomAddr keccakRcAtom.id, dqDesc,
    keccakZeroState, keccakZeroState, msg0, msg1,
    [out0, out1, pl.atomAddr keccakRcAtom.id, desc, p1, BitVec.ofNat 64 msg1.length,
     ab 0 + 480#64 + BitVec.ofNat 64 msg1.length, desc + 16#64]⟩
  have hEnv19 :
      ([Val.int .w8 (BitVec.truncate ProofLib.V4.W.w8.bits 6#64),
        Val.int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 msg1.length),
        Val.int .w64 (ab 0 + 480#64), Val.int .w64 p1, Val.int .w64 (ab 0 + 480#64),
        Val.int .w64 144#64, Val.int .w64 (BitVec.ofNat 64 msg1.length), Val.int .w64 0#64,
        Val.int .w64 (ab 0 + 480#64), Val.int .w64 144#64, Val.int .w64 p1,
        Val.int .w64 (desc + 16#64), Val.int .w64 16#64, Val.int .w64 6#64,
        Val.int .w64 (BitVec.ofNat 64 msg1.length), Val.int .w64 0#64,
        Val.int .w64 (ab 0 + 624#64), Val.int .w64 (pl.atomAddr keccakRcAtom.id),
        Val.int .w64 desc, Val.int .w64 out0, Val.int .w64 out1] : List Val) =
      b19Env72.map (BVal.denote c19) := by
    simp [b19Env72, BVal.denote, BBase.denote, c19]; rfl
  rw [show blk19_72.term = .br 20 [132, 150, 149, 147, 146, 3, 19, 46, 62, 5, 57, 74, 67, 11, 16,
    108, 21, 49, 77, 12, 59, 106, 54, 9, 0, 27] from rfl]
  rw [hEnv19]
  ipm goal apply by wpOps_br_of_check c19 rfl rfl (by dsimp only [c19]; decide)
    (by dsimp only [c19]; decide) (by dsimp only [c19]; decide) chk72_b19 (hz := fun _ => ⟨rfl, rfl⟩)
  ipm goal split left [hz400, hpad0, hpad1_71, hpad1_last]
  · rw [bSlotsProp_append, bSlotsProp_append,
      ← ptsTo_packDualState_eq_bSlots c19 .ab0 0 false,
      ← ptsTo_blk_eq_bSlots c19 .ab0 400 4 false rfl (by decide),
      ← ptsTo_pad1Pre_eq_bSlots c19 .ab0 480 4 rfl (by decide) (by dsimp only [c19]; decide)]
    simp only [BBase.denote, BSemCtx.pad1Pre, BSemCtx.rateBytes, c19, BitVec.add_zero, hdrop1]
    ipm frame
  ipm intro hsl19
  have hsl19_eq :
      KeccakNeonBlockSim.bSlotsProp c19
        (scratchSlotsList .ab0 0 11 ++ loopSlotsList spec72.slots true ++
         blkSlotsList .ab0 400 4 false ++ blkSlotsList .ab0 480 4 true) =
      (((scratchChain (ab 0) 0 11 ∗
         KeccakNeonPermute.loopSlotsProp (ab 0) c19.s0' c19.s1' spec72.slots) ∗
        ptsTo (ab 0 + 400#64) .full (keccakLastBlock 72 0x06#8 msg0)) ∗
       ptsTo (ab 0 + 480#64) .full (keccakLastBlock 72 0x06#8 msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c19 .ab0 0 11, ← loopSlotsProp_eq_bSlots c19 _ true,
      ← ptsTo_blk_eq_bSlots c19 .ab0 400 4 false rfl (by decide),
      ← ptsTo_blk_eq_bSlots c19 .ab0 480 4 true rfl (by decide)]; rfl
  ipm have [[[hscr11, hslots], hpad0], hpad1] consuming hsl19 by Entails.of_eq hsl19_eq
  dsimp only [b19Exp72]
  rw [map_loopParamsBVal c19 true .rcBase (.const64 0#64) (pl.atomAddr keccakRcAtom.id) 0#64 _ _ rfl rfl]
  ipm goal apply by wpBlockTerm_keccak24_of_check spec72 spec72_check c19.s0' c19.s1'
    [.int .w64 out0, .int .w64 out1, .int .w64 (ab 0 + 480#64)]
  ipm goal split left []; · ipm goal exact hrc
  ipm goal split left [hslots]; · ipm goal exact hslots
  ipm intro [_hrc, hslots]
  let c24 : BSemCtx := ⟨9, 0x06#8, ab 0, pl.atomAddr keccakRcAtom.id, dqDesc,
    keccakF1600 c19.s0', keccakF1600 c19.s1', msg0, msg1, [out0, out1]⟩
  have hb24 : KeccakNeonPermute.evalLoopExitArgs (ab 0) c24.s0 c24.s1 (pl.atomAddr keccakRcAtom.id)
      [.int .w64 out0, .int .w64 out1, .int .w64 (ab 0 + 480#64)] spec72.exitArgs =
      b24In72.map (BVal.denote c24) := by
    dsimp only [b24In72]; rw [map_loopExitBVal c24 .rcBase (pl.atomAddr keccakRcAtom.id) _ _ rfl]
    simp only [List.map, BVal.denote, BBase.denote, c24, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
  rw [hb24]
  ipm goal apply by wpBlockTerm_ret_of_check c24 rfl rfl (by dsimp only [c24]; decide)
    (by dsimp only [c24]; decide) (by dsimp only [c24]; decide) (blk := blk24_72) rfl rfl chk72_b24
  ipm goal split left [hslots, ho0, ho1]
  · rw [bSlotsProp_append, bSlotsProp_append, ← loopSlotsProp_eq_bSlots c24 _ false,
      ← ptsToUninit16s_eq_bSlots c24 (.pass 0) 0 4 (by decide),
      ← ptsToUninit16s_eq_bSlots c24 (.pass 1) 0 4 (by decide)]
    simp only [BBase.denote, c24, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
    ipm frame
  ipm intro hsl24
  have hsl24_eq :
      KeccakNeonBlockSim.bSlotsProp c24
        (scratchSlotsList .ab0 176 14 ++ sqzSlotsList (.pass 0) 0 4 false ++ sqzSlotsList (.pass 1) 0 4 true) =
      ((scratchChain (ab 0) 176 14 ∗ ptsTo out0 .full (sha3_512List msg0)) ∗
       ptsTo out1 .full (sha3_512List msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_scratch_eq c24 .ab0 176 14,
      bSlots_sqz_eq_extract c24 (.pass 0) 0 4 false (by dsimp only [c24]; decide) (by decide),
      bSlots_sqz_eq_extract c24 (.pass 1) 0 4 true (by dsimp only [c24]; decide) (by decide)]
    simp only [BBase.denote, c24, c19, BSemCtx.s0', BSemCtx.s1',
      BSemCtx.blk0, BSemCtx.blk1, BSemCtx.rateBytes, Bool.false_eq_true, ↓reduceIte,
      show 8 * 9 = 72 from rfl, show 16 * 4 = 64 from rfl,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, BitVec.add_zero, extract_sha3_512_eq hlt0, extract_sha3_512_eq hlt1]
  ipm have [[hscr14, ho0], ho1] consuming hsl24 by Entails.of_eq hsl24_eq
  have hscr11_u : scratchChain (ab 0) 0 11 ⊢ |==> ptsToUninit (ab 0) 176 := by
    simpa [BitVec.add_zero] using scratchChain_bupd_uninit16 (ab 0) 0 11 (by decide)
  ipm update hu176 consuming hscr11 by hscr11_u
  ipm update hu400 consuming hpad0 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 72 0x06#8 msg0)
  ipm update hu480 consuming hpad1 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 72 0x06#8 msg1)
  ipm update hu224 consuming hscr14 by scratchChain_bupd_uninit16 (ab 0) 176 14 (by decide)
  ipm goal apply by AtomSep.bupd_intro; dsimp only [List.map, BVal.denote, BBase.denote, c24]
  ipm goal apply hyp hcont; ipm frame

/-! ## 3. Main V5 Proof & Exported AAPCS64 `AbiCallOk` Contracts -/

private def Keccak72Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_72_06Atom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak72Ctx (pl : LinkPlacement) : SepPersistent (Keccak72Ctx pl) := by
  unfold Keccak72Ctx; infer_instance

private def keccak2_72_06V4Spec (pl : LinkPlacement) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ⌜args.length = 3 ∧
      (∃ a0, args.getD 0 (.int .w64 0#64) = .int .w64 a0) ∧
      (∃ a1, args.getD 1 (.int .w64 0#64) = .int .w64 a1) ∧
      (∃ a2, args.getD 2 (.int .w64 0#64) = .int .w64 a2) ∧
      msg0.length = msg1.length ∧ msg0.length < 72 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    RODataAtomLoaded keccakRcAtom pl ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit out0 64 ∗ ptsToUninit out1 64
  post := fun args _ =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1)

private theorem keccak2_72_06_wp_ok {pl : LinkPlacement}
    {onExit : ProcessOutcome → Prop}
    {dqDesc dq0 dq1 : Dfrac} {p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((keccak2_72_06V4Spec pl dqDesc dq0 dq1 p0 p1 msg0 msg1).pre args ∗
      allocaRes mlkemV5Keccak2_72_06_l1.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased (envCtx72 pl) { tlsBase := 0#64 } mlkemV5Keccak2_72_06_l1 ab
      (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
        (keccak2_72_06V4Spec pl dqDesc dq0 dq1 p0 p1 msg0 msg1).post args rets))
      (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
        (keccak2_72_06V4Spec pl dqDesc dq0 dq1 p0 p1 msg0 msg1).post args rets))
      (fun out _ => onExit out) args := by
  dsimp only [keccak2_72_06V4Spec]
  have halloc_eq : allocaRes mlkemV5Keccak2_72_06_l1.allocas ab =
      (⌜(ab 0).toNat + 560 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 560 ∗ emp) := rfl
  rw [halloc_eq]
  ipm enter as [[pure hp, pers hrc, hdesc, hm0, hm1, ho0, ho1], [pure hab_bnd, h560, hemp]]
  rcases hp with ⟨hlen3, ⟨desc, hd_eq⟩, ⟨out0, ho0_eq⟩, ⟨out1, ho1_eq⟩, hlen_eq, hlt0, hp0_bnd, hp1_bnd⟩
  have hargs : args = [.int .w64 desc, .int .w64 out0, .int .w64 out1] := by
    match args, hlen3, hd_eq, ho0_eq, ho1_eq with
    | [_, _, _], _, rfl, rfl, rfl => rfl
  subst hargs
  dsimp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64]
  have hlt1 : msg1.length < 72 := by omega
  have hpad0_bnd : (ab 0 + 400#64).toNat + msg0.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm have [hd0, hd1, hd2, hd3] consuming hdesc by
    Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length)
  ipm have [hu288, hu288_16, hu96, hupad0, hupad0_8, hupad1, hupad1_8] consuming h560 by
    Entails.of_eq (split_uninit_560_b0 (ab 0))
  ipm exit
  dsimp only [wpFnTerm]
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk0_72) rfl ?_
  wp_erased_steps
  refine ProofLib.Arm64.V4.wpTerm_condBr_true_erased ?_ ?_
  · dsimp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.asBool]
    have hule : (72#64 : BitVec 64).ule (BitVec.ofNat 64 msg0.length) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show msg0.length < 2 ^ 64 by omega),
        show (72#64 : BitVec 64).toNat = 72 from rfl, decide_eq_false_iff_not]
      omega
    rw [hule]; rfl
  · dsimp only [envGetList, List.map, ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [umulh_magic72_lsr6_eq_zero hlt0,
      show ProofLib.Arm64.V4.arm64V4Arch.symAddr (envCtx72 pl) 0 = pl.atomAddr keccakRcAtom.id from rfl]
    simp only [show (0#64 : BitVec 64) ||| out1 = out1 from BitVec.zero_or,
      show (0#64 : BitVec 64) ||| out0 = out0 from BitVec.zero_or,
      show (0#64 : BitVec 64) ||| desc = desc from BitVec.zero_or]
    refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk18_72) rfl ?_
    ipm enter as [hz288, pers hrc, [[[[[[[[[[[[[hm0, hm1], ho0], ho1], hemp], hd0], hd1], hd2], hd3], hu288], hu96], hupad0], hupad0_8], hupad1], hupad1_8]
    ipm have hz288 consuming hz288 by
      Entails.of_eq (congrArg (ptsTo (ab 0 + 288#64) .full) leBytes128_zero_eq)
    have hsp288 := ptsToUninit_eq_chunks (ab 0) 0 (List.replicate 18 16) (by decide) (by decide)
    simp only [uninitChunks, List.replicate, List.sum_cons, List.sum_nil, Nat.reduceAdd,
      BitVec.add_zero] at hsp288
    ipm have [u0, u16, u32, u48, u64, u80, u96, u112, u128, u144, u160, u176, u192, u208, u224, u240, u256, u272]
      consuming hu288 by Entails.of_eq hsp288
    have hsp96 := ptsToUninit_eq_chunks (ab 0) 304 (List.replicate 6 16) (by decide) (by decide)
    simp only [uninitChunks, List.replicate, List.sum_cons, List.sum_nil, Nat.reduceAdd] at hsp96
    ipm have [u304, u320, u336, u352, u368, u384] consuming hu96 by Entails.of_eq hsp96
    have hup0 := split_uninit_72_pad (ab 0) 400
    simp only [uninitChunks, Nat.reduceAdd] at hup0
    ipm have [up0, up16, up32, up48, up64] consuming hupad0 by Entails.of_eq hup0
    set k18 := (fun env' => wpTerm arm64V4Arch .erased (envCtx72 pl) 18
      (wpBlockTerm arm64V4Arch .erased (envCtx72 pl) { tlsBase := 0#64 } mlkemV5Keccak2_72_06_l1 ab
        (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1)))
        (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1)))
        (fun out _ => onExit out))
      (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1)))
      (fun rets => |==> (allocaRes mlkemV5Keccak2_72_06_l1.allocas ab ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo out0 .full (sha3_512List msg0) ∗ ptsTo out1 .full (sha3_512List msg1)))
      blk18_72.term env')
    simp only [blk18_72, mlkemV5Keccak2_72_06_l1, List.getElem_cons_succ, List.getElem_cons_zero,
      List.reverse, List.reverseAux]
    -- O(1) stepping of B18 ops 0..86 (1 load + 29 zero-stores, zero sepConj search)
    step_su16_72 (ab 0 + 192#64) u192 z192
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by wpOps_load_wand (addr := desc) (dq := dqDesc) (bs := leBytes64 p0)
      (v := .int .w64 p0)
    ipm goal split left [hd0]; · ipm goal exact hd0
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, AtomSep.length_leBytes64 p0,
        by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
    ipm intro hd0
    step_su16_72 (ab 0) u0 z0; step_su16_72 (ab 0 + 16#64) u16 z16
    step_su16_72 (ab 0 + 224#64) u224 z224; step_su16_72 (ab 0 + 304#64) u304 z304
    step_su16_72 (ab 0 + 32#64) u32 z32; step_su16_72 (ab 0 + 384#64) u384 z384
    step_su16_72 (ab 0 + 48#64) u48 z48; step_su16_72 (ab 0 + 64#64) u64 z64
    step_su16_72 (ab 0 + 80#64) u80 z80; step_su16_72 (ab 0 + 96#64) u96 z96
    step_su16_72 (ab 0 + 112#64) u112 z112; step_su16_72 (ab 0 + 128#64) u128 z128
    step_su16_72 (ab 0 + 144#64) u144 z144; step_su16_72 (ab 0 + 160#64) u160 z160
    step_su16_72 (ab 0 + 256#64) u256 z256; step_su16_72 (ab 0 + 272#64) u272 z272
    step_su16_72 (ab 0 + 208#64) u208 z208; step_su16_72 (ab 0 + 320#64) u320 z320
    step_su16_72 (ab 0 + 336#64) u336 z336; step_su16_72 (ab 0 + 176#64) u176 z176
    step_su16_72 (ab 0 + 240#64) u240 z240; step_su16_72 (ab 0 + 368#64) u368 z368
    step_su16_72 (ab 0 + 352#64) u352 z352
    step_su8_72 (ab 0 + 464#64) up64 zp64
    step_su16_72 (ab 0 + 400#64) up0 zp0; step_su16_72 (ab 0 + 416#64) up16 zp16
    step_su16_72 (ab 0 + 432#64) up32 zp32; step_su16_72 (ab 0 + 448#64) up48 zp48
    -- Merge 400B zero state and 72B zero pad0 in O(1), then split pad0 at msg0.length for memcpy!
    have hz400_eq : ptsTo (ab 0) .full (packDualState keccakZeroState keccakZeroState) =
        zeroChunks (ab 0) 0 (List.replicate 25 16) := by
      have h := ptsTo_zeroChunks_eq (ab 0) 0 (List.replicate 25 16) (by decide) (by decide)
      rw [show (List.replicate 25 16).sum = 400 from rfl, BitVec.add_zero] at h
      rw [packDualState_zero]; exact h
    simp only [zeroChunks, List.replicate, Nat.reduceAdd, BitVec.add_zero] at hz400_eq
    ipm have hz400 consuming [z0, z16, z32, z48, z64, z80, z96, z112, z128, z144, z160, z176, z192,
      z208, z224, z240, z256, z272, hz288, z304, z320, z336, z352, z368, z384] by
      Entails.of_eq hz400_eq.symm
    have hzp0_eq := merge_zero_72_pad (ab 0) 400
    simp only [zeroChunks, Nat.reduceAdd] at hzp0_eq
    ipm have hpad0 consuming [zp0, zp16, zp32, zp48, zp64] by Entails.of_eq hzp0_eq.symm
    ipm have [hpad0_pre, hpad0_tail] consuming hpad0 by
      Entails.of_eq (replicate_split_at (ab 0 + 400#64) (rateBytes := 72) (remLen := msg0.length)
        (by omega) (by decide))
    -- Op.call 1 1 [52, 41, 40]: memcpy(ab 0 + 400, p0, msg0.length)
    ipm goal apply by
      wpOps_call_wand (memcpyFullV4Spec 1 dq0 (List.replicate msg0.length 0#8) msg0)
        ⟨rfl, rfl, dq0, List.replicate msg0.length 0#8, msg0, rfl⟩
    have hshl0 : (0#64 + 0#64 <<< ((3#64).toNat % ProofLib.V4.W.w64.bits)) <<<
        ((3#64).toNat % ProofLib.V4.W.w64.bits) = 0#64 := rfl
    ipm goal split left [hpad0_pre, hm0]
    · simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, hshl0,
        show ab 0 + 624#64 - 224#64 = ab 0 + 400#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
        BitVec.add_zero, BitVec.sub_zero]
      ipm goal split left []
      · ipm goal pure
        have hlen_nat : (BitVec.ofNat 64 msg0.length).toNat = msg0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by simp [hlen_nat], by simp [hlen_nat], by simpa [hlen_nat] using hpad0_bnd,
          by simpa [hlen_nat] using hp0_bnd⟩
      · ipm frame
    simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, hshl0,
      show ab 0 + 624#64 - 224#64 = ab 0 + 400#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      BitVec.add_zero, BitVec.sub_zero]
    ipm intro retVals, [hpad0_msg, hm0, pure hret]
    subst hret
    simp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    have hsp0_strb := pad_pre_strb (ab 0 + 400#64) (rateBytes := 72) (remLen := msg0.length) hlt0 (by decide)
    ipm have [hpad0_ds, hpad0_rem] consuming hpad0_tail by Entails.of_eq hsp0_strb
    -- ops 88..90: 3x Op.isaRaw 280 (preserveLow64)
    ipm goal apply by wpOps_isaRaw_280_wand (v := 0#128)
    ipm goal split left []; · ipm goal pure; rfl
    ipm intro _v1, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := 0#128)
    ipm goal split left []; · ipm goal pure; rfl
    ipm intro _v2, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := 0#128)
    ipm goal split left []; · ipm goal pure; rfl
    ipm intro _v3, pure _
    -- ops 91..95: strb 0x06 at ab 0 + 400 + msg0.length
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by wpOps_store_full_wand (addr := ab 0 + 400#64 + BitVec.ofNat 64 msg0.length)
      (oldBs := [0#8]) (newBs := [0x06#8])
    ipm goal split left [hpad0_ds]; · ipm goal exact hpad0_ds
    ipm goal split left []
    · ipm goal pure
      exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64],
        rfl, rfl⟩
    ipm intro hpad0_ds
    -- Merge pad0 after strb 0x06, split at byte 71, split hupad1 into [16,16,16,16,8]
    have hm0_strb := pad_after_strb_merge (ab 0 + 400#64) (rateBytes := 72) 0x06#8 msg0 hlt0 (by decide)
    ipm have hpad0_prelast consuming [hpad0_msg, hpad0_ds, hpad0_rem] by Entails.of_eq hm0_strb
    have hsp0_last := pad0_split_last (ab 0 + 400#64) (rateBytes := 72) (by decide) 0x06#8 msg0 hlt0 (by decide)
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceSub, Nat.reduceAdd] at hsp0_last
    ipm have [hpad0_71, hpad0_last] consuming hpad0_prelast by Entails.of_eq hsp0_last
    have hup1 := split_uninit_72_pad (ab 0) 480
    simp only [uninitChunks, Nat.reduceAdd] at hup1
    ipm have [up1_0, up1_16, up1_32, up1_48, up1_64] consuming hupad1 by Entails.of_eq hup1
    -- ops 96..99: ldrb pad0[71]
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by wpOps_load_wand (addr := ab 0 + 471#64) (dq := .full)
      (bs := [(KeccakNeon72Pad.padPreLast 72 0x06#8 msg0).getD 71 0#8])
      (v := .int .w8 ((KeccakNeon72Pad.padPreLast 72 0x06#8 msg0).getD 71 0#8))
    ipm goal split left [hpad0_last]; · ipm goal exact hpad0_last
    ipm goal split left []
    · ipm goal pure
      exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some, ProofLib.V4.Val.as64, bv64_add_ofNat,
            Nat.reduceAdd, Nat.reducePow, Nat.reduceMod],
        rfl, rfl⟩
    ipm intro hpad0_last
    -- ops 100..103: ldr len1 from desc + 24
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by wpOps_load_wand (addr := desc + 24#64) (dq := dqDesc)
      (bs := leBytes64 (BitVec.ofNat 64 msg1.length))
      (v := .int .w64 (BitVec.ofNat 64 msg1.length))
    ipm goal split left [hd3]; · ipm goal exact hd3
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, AtomSep.length_leBytes64 _,
        by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
    ipm intro hd3
    -- ops 104..129: zero pad1 ([up1_64, up1_0, up1_16, up1_32, up1_48])
    step_su8_72 (ab 0 + 544#64) up1_64 zp1_64
    step_su16_72 (ab 0 + 480#64) up1_0 zp1_0; step_su16_72 (ab 0 + 496#64) up1_16 zp1_16
    step_su16_72 (ab 0 + 512#64) up1_32 zp1_32; step_su16_72 (ab 0 + 528#64) up1_48 zp1_48
    -- ops 130..133: strb (pad0[71] ||| 0x80) at ab 0 + 471
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by wpOps_store_full_wand (addr := ab 0 + 471#64)
      (oldBs := [(KeccakNeon72Pad.padPreLast 72 0x06#8 msg0).getD 71 0#8])
      (newBs := [(KeccakNeon72Pad.padPreLast 72 0x06#8 msg0).getD 71 0#8 ||| 0x80#8])
    ipm goal split left [hpad0_last]; · ipm goal exact hpad0_last
    ipm goal split left []
    · ipm goal pure
      exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, bv64_add_ofNat,
            Nat.reduceAdd, Nat.reducePow, Nat.reduceMod],
        rfl,
        by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ↓reduceDIte]
           congr 1; bv_solve⟩
    ipm intro hpad0_last
    -- ops 134..135 -> nil -> k18 -> condBr false to B19
    ipm goal apply by wpOps_skipPure_entails _ _ _
    dsimp_pure72
    ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
    ipm goal apply by (show _ ⊢ k18 _ from by
      dsimp only [k18]; rw [blk18_72_term_eq]; exact wpTerm_condBr_false_entails)
    ipm goal split left []
    · ipm goal pure
      dsimp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.asBool]
      rw [hlen_eq, BitVec.sub_self]
      simp [ProofLib.V4.evalCmpPred]
    -- Merge final pad0 and zero pad1, then invoke keccak72_b19_to_end!
    have hdrop0 : msg0.drop ((msg0.length / 72) * 72) = msg0 := by
      rw [Nat.div_eq_of_lt hlt0]; simp
    have hm0_last := pad0_merge_last (ab 0 + 400#64) (rateBytes := 72) (by decide)
      (ds := 0x06#8) (by decide) msg0 (by decide)
    rw [hdrop0] at hm0_last
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceSub, Nat.reduceAdd] at hm0_last
    ipm have hpad0 consuming [hpad0_71, hpad0_last] by Entails.of_eq hm0_last
    have hzp1_eq := merge_zero_72_pad (ab 0) 480
    simp only [zeroChunks, Nat.reduceAdd] at hzp1_eq
    ipm have hpad1 consuming [zp1_0, zp1_16, zp1_32, zp1_48, zp1_64] by Entails.of_eq hzp1_eq.symm
    dsimp only [envGetList, List.map, ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [show BitVec.zeroExtend 64 (6#32) = 6#64 from rfl]
    ipm goal apply by keccak72_b19_to_end (dqDesc := dqDesc) (dq1 := dq1) hlen_eq hlt0 hlt1 hp1_bnd hpad1_bnd
    ipm goal split left [hd2, hm1, ho0, ho1, hz400, hpad0, hpad1]
    · ipm frame
    ipm intro [hd2, hm1, ho0, ho1, hu176, hu224, hu400, hu480]
    ipm have hu560 consuming [hu176, hu224, hu400, hupad0_8, hu480, hupad1_8] by
      Entails.of_eq (merge_uninit_560_end (ab 0)).symm
    ipm have hdesc consuming [hd0, hd1, hd2, hd3] by
      Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm
    ipm goal split left [hu560, hemp]
    · rw [halloc_eq]; ipm goal split left []; · ipm goal pure; exact hab_bnd
      ipm frame
    · ipm frame

/-- Dual-buffer `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B inputs). -/
theorem keccak2_72_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven : emp ⊢ AtomLiveVeneersLoaded keccak2_72_06Atom mlkemV5Keccak2_72_06_hints pl :=
    atomLiveVeneers_of_allowed keccak2_72_06Atom mlkemV5Keccak2_72_06_hints pl [0x5b4, 0x5fc]
      (by decide +kernel) (fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl
        · exact hpl.ven_k48_06_mc0
        · exact hpl.ven_k48_06_mc1)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    keccak2_72_06Atom pl (Keccak72Ctx pl)
    mlkemV5Keccak2_72_06_ccTable mlkemV5Keccak2_72_06_cc mlkemV5Keccak2_72_06_hints
    mlkemV5Keccak2_72_06_l1 (envCtx72 pl) 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide +kernel)
    (by unfold Keccak72Ctx; ipm enter as [hc, _, _]; ipm goal exact hc)
    (by ipm enter as [pers _hc]; ipm goal apply by hven; ipm frame)
    mlkemV5Keccak2_72_06_atom_ok
    (by intro _ _; omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [mlkemV5Keccak2_72_06_hints, List.mem_singleton] at hmem; subst hmem
      rcases hcall with ⟨_, _, dq, dstBs, srcBs, rfl⟩
      simp only [mlkemV5Keccak2_72_06_ccTable, GeneratedLean.VDec.MlKemV5Keccak2_72_06Decomp.mlkemV5Keccak2_72_06_ccEntries,
        List.find?, Option.map] at hcc
      cases hcc
      refine ⟨rfl, ?_⟩
      have hfl : sig.flavor = .sysv := by
        simp only [ProofLib.Arm64.V4.callConvToCallSig?, ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
        cases hsig; rfl
      have hres : pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      rw [hres]
      refine Entails.trans (by unfold Keccak72Ctx; ipm enter as [_, hmc, _]; ipm goal exact hmc)
        (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hsig hfl))
    (hSyms := fun desc hmem => by
      simp only [mlkemV5Keccak2_72_06_hints, List.mem_singleton] at hmem; subst hmem
      simp [envCtx72, AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl)
  refine AbiCallOk.mono_ctx
    (by unfold KeccakNeonLoadedCtx Keccak72Ctx; ipm enter as [_, _, _, _, h1, h2, h3]; ipm frame)
    (abiCallOk_absorb_ctx (P := RODataAtomLoaded keccakRcAtom pl)
      (by unfold Keccak72Ctx; ipm enter as [_, _, hrc]; ipm goal exact hrc)
      (ProofLib.Arm64.V4.Bridges.abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
        (v4Spec := keccak2_72_06V4Spec pl dqDesc dq0 dq1 p0 p1 msg0 msg1)
        (by dsimp [keccak2_72_06Spec, mlkemV5Keccak2_72_06_hints]; omega)
        (fun rb => by
          dsimp only [keccak2_72_06Spec, keccak2_72_06V4Spec, readCallConvArgs, mlkemV5Keccak2_72_06_cc,
            List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, Val.as64]
          ipm enter as [hrc, [pure hp, hdesc, hm0, hm1, ho0, ho1]]
          rcases hp with ⟨h1, h2, h3, h4⟩
          ipm goal split left []
          · ipm goal pure
            exact ⟨rfl, ⟨rb.x0, rfl⟩, ⟨rb.x1, rfl⟩, ⟨rb.x2, rfl⟩, h1, h2, h3, h4⟩
          · ipm frame)
        (fun rb _ => by
          dsimp only [keccak2_72_06Spec, keccak2_72_06V4Spec, readCallConvArgs, mlkemV5Keccak2_72_06_cc,
            List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, Val.as64]
          exact Entails.rfl)
        hLower (fun args ab _ => keccak2_72_06_wp_ok args ab)))

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512`). -/
theorem keccak2_72_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_72_06 (keccak2_72_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
