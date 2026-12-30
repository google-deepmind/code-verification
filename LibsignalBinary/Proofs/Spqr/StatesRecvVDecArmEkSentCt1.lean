/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
meta import Lean
meta import ProofLib.Core.V4.Tactics.ErasedStep
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` V5 Proof — Arm 4 `EkSentCt1Received` (`StatesRecvVDecArmEkSentCt1`)

ProofLib V5 proof of Arm 4 (`EkSentCt1Received`, tag `6`,
`blk 6 → {73 → {74 → {108 → 175, 75 → 76 → {165 → 168 → 169 → 174, 77 → 70 → 174}}, 78 → 174}, 7 → {78 → 174, 8 → tailCall 3}}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val V4Fn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedNoHeaderReceivedOwn ChunkedEkSentCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf StatesRootKeyMaxOk LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts EkSentCt1RecvCt2ResOwn ekSentCt1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvPatchFn statesRecvEnvCtx statesRecvL2
  epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  epilogue_174_elimUninit epilogue_174_elimBupd bupd_elim_blk174 epilogue_174_finish_ok
  hab_ab_bnd hab_ab_al8 statesRecvJtAtom_bytes_len
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim ptsTo_take_drop_eq slice_append_contig
  ptsTo_split_out960_err reclaim_self_tag_bs_tail blk108_err_ok wpOps_call_memcpy
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args wpOps_call_v5_1_args wpTerm_tailCall_v5_void_args
  bupd_apply_before_store ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  ptsTo_discarded_subslice val_decodeLE_w64_slice val_decodeLE_w128_slice val_eq_64
  reclaim_self_after_drop
  epilogue174Args pack_epilogue_result_none
  logFilterOff_ule2 logFilterOff_repack
  open_spqrErrorOwn open_chunkedEkSentCt1ReceivedOwn
  open_noHeaderReceivedOwn open_epochSecretOwn messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueSliceBytes epilogueStateBytes_take464_off epilogueStateBytes_take512_off
)

attribute [local instance] epilogue_174_elimUninit epilogue_174_elimBupd

/-! ## 0. Local V5 Epilogue & Reclaim Helpers -/


private theorem ptsTo_bupd_uninit_16_any (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_bupd_uninit_len (n := 16) (by simp)


private theorem ptsTo_split_out960_w64_4 (outPtr : BitVec 64) (outBs : List (BitVec 8))
    (hout : outBs.length = 960) :
    ptsTo outPtr .full outBs =
      (ptsTo outPtr .full (outBs.take 8) ∗
       ptsTo (outPtr + 8#64) .full ((outBs.drop 8).take 8) ∗
       ptsTo (outPtr + 16#64) .full ((outBs.drop 16).take 8) ∗
       ptsTo (outPtr + 24#64) .full ((outBs.drop 24).take 8) ∗
       ptsTo (outPtr + 32#64) .full (outBs.drop 32)) := by
  rw [ptsTo_take_drop_eq outPtr .full outBs 8 (by omega) (by omega)]
  rw [ptsTo_take_drop_eq (outPtr + 8#64) .full (outBs.drop 8) 8 (by simp [hout]) (by simp [hout])]
  rw [ptsTo_take_drop_eq (outPtr + 8#64 + 8#64) .full ((outBs.drop 8).drop 8) 8
    (by simp [hout]) (by simp [hout])]
  rw [ptsTo_take_drop_eq (outPtr + 8#64 + 8#64 + 8#64) .full (((outBs.drop 8).drop 8).drop 8) 8
    (by simp [hout]) (by simp [hout])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem take_drop_prefix_only (tag : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hk : 8 ≤ k) :
    List.take n (List.drop k (leBytes64 tag ++ bs)) = List.take n (List.drop (k - 8) bs) := by
  rw [List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append]

private theorem reclaim_17x16_ab160 (ab : AllocaId → BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : BitVec 128) :
    (ptsTo (ab 0 + 160#64) .full (leBytes128 v0) ∗ ptsTo (ab 0 + 176#64) .full (leBytes128 v1) ∗
      ptsTo (ab 0 + 192#64) .full (leBytes128 v2) ∗ ptsTo (ab 0 + 208#64) .full (leBytes128 v3) ∗
      ptsTo (ab 0 + 224#64) .full (leBytes128 v4) ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 v5) ∗
      ptsTo (ab 0 + 256#64) .full (leBytes128 v6) ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 v7) ∗
      ptsTo (ab 0 + 288#64) .full (leBytes128 v8) ∗ ptsTo (ab 0 + 304#64) .full (leBytes128 v9) ∗
      ptsTo (ab 0 + 320#64) .full (leBytes128 v10) ∗ ptsTo (ab 0 + 336#64) .full (leBytes128 v11) ∗
      ptsTo (ab 0 + 352#64) .full (leBytes128 v12) ∗ ptsTo (ab 0 + 368#64) .full (leBytes128 v13) ∗
      ptsTo (ab 0 + 384#64) .full (leBytes128 v14) ∗ ptsTo (ab 0 + 400#64) .full (leBytes128 v15) ∗
      ptsTo (ab 0 + 416#64) .full (leBytes128 v16)) ⊢ |==> ptsToUninit (ab 0 + 160#64) 272 := by
  generalize hbase_p : ab 0 + 160#64 = _p
  have hbase_eq : ab 0 = _p + (-160#64) := by rw [← hbase_p]; simp [BitVec.add_assoc]
  conv_lhs => rw [hbase_eq]; simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
  prog_alloca_reclaim

private theorem add_lt63_ne0 (x c : BitVec 64) (hx : x.toNat < 2 ^ 63) (hc : 0 < c.toNat)
    (hc2 : c.toNat < 2 ^ 63) : (x + c == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  have hlt : x.toNat + c.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt] at h1
  omega

private theorem wpOps_load64_928_pulled
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hPull : P = AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsTo base .full bs) F)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hCont : AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (word64OfBytesLE bs off) :: env) k)) :
    AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (.load .w64 addrVar :: rest) env k) := by
  refine ProofLib.V4.Tactics.wpOps_load_slice_pulled_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    (w := .w64) (idx := off) hPull hAddr hBnd ?_
  rwa [val_decodeLE_w64_slice]

private theorem wpOps_load128_928_pulled
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hPull : P = AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsTo base .full bs) F)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 16 ≤ bs.length)
    (hCont : AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (.v128 (word128OfBytesLE bs off) :: env) k)) :
    AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (.load .w128 addrVar :: rest) env k) := by
  refine ProofLib.V4.Tactics.wpOps_load_slice_pulled_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    (w := .w128) (idx := off) hPull hAddr hBnd ?_
  rwa [val_decodeLE_w128_slice bs off hBnd]

private theorem wpOps_store128_uninit_pulled
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {v : BitVec 128}
    (hPull : P = AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsToUninit a 16) F)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hVal : ProofLib.V4.envGet env valVar = .v128 v)
    (hCont : AtomSep.IPM.IpmLogic.Entails
      (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsTo a .full (leBytes128 v)) F)
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)) :
    AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (.store .w128 addrVar valVar :: rest) env k) := by
  rw [hPull]
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    (w := .w128) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w128]
  exact hCont

private theorem wpOps_store64_uninit_pulled
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a v : BitVec 64}
    (hPull : P = AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsToUninit a 8) F)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hVal : ProofLib.V4.envGet env valVar = .int .w64 v)
    (hCont : AtomSep.IPM.IpmLogic.Entails
      (AtomSep.IPM.IpmLogic.sepConj (ptsToU64 a .full v) F)
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)) :
    AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k) := by
  rw [hPull]
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    (w := .w64) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w64]
  exact hCont

private theorem wpOps_store64_full_pulled
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P atom F : SepProp} {a v : BitVec 64} {oldBs : List (BitVec 8)}
    (hPull : P = AtomSep.IPM.IpmLogic.sepConj atom F)
    (hAtom : atom = AtomSep.IPM.IpmLogic.ptsTo a .full oldBs)
    (hLen : oldBs.length = 8)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hVal : ProofLib.V4.envGet env valVar = .int .w64 v)
    (hCont : AtomSep.IPM.IpmLogic.Entails
      (AtomSep.IPM.IpmLogic.sepConj (ptsToU64 a .full v) F)
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)) :
    AtomSep.IPM.IpmLogic.Entails P
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k) := by
  rw [hPull, hAtom]
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    (w := .w64) hAddr hLen ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w64]
  exact hCont

private meta def envLookupExpr? (env : Lean.Expr) (idx : Nat) : Lean.MetaM (Option Lean.Expr) := do
  let mut cur := env
  let mut i := idx
  while i > 0 do
    cur := (← Lean.Meta.whnfR cur.consumeMData).consumeMData
    if cur.isAppOfArity ``List.cons 3 then
      cur := cur.getAppArgs[2]!
      i := i - 1
    else
      return none
  cur := (← Lean.Meta.whnfR cur.consumeMData).consumeMData
  if cur.isAppOfArity ``List.cons 3 then
    return some cur.getAppArgs[1]!
  return none

private meta def extractAbOffset? (abExpr addr : Lean.Expr) : Lean.MetaM (Option Nat) := do
  let ab0 := Lean.mkApp abExpr (Lean.mkNatLit 0)
  let mut cur := addr.consumeMData
  let mut total : Nat := 0
  for _ in [:8] do
    if ← Lean.Meta.withTransparency .reducible <| Lean.Meta.isDefEq cur ab0 then
      return some total
    if cur.isAppOfArity ``HAdd.hAdd 6 then
      let a := cur.getAppArgs[4]!.consumeMData
      let b := cur.getAppArgs[5]!.consumeMData
      if let some offB ← ProofLib.V4.Tactics.evalBv64Lit? b then
        total := total + offB
        cur := a
        continue
    return none
  return none

private theorem bv64_add_928_off (x : BitVec 64) (off : Nat) :
    x + BitVec.ofNat 64 (928 + off) = (x + 928#64) + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc]
  congr 1
  exact BitVec.ofNat_add 928 off

private theorem bv64_add_add_928_off (x : BitVec 64) (a b off : Nat)
    (h : BitVec.ofNat 64 a + BitVec.ofNat 64 b = 928#64 + BitVec.ofNat 64 off) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = (x + 928#64) + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc, BitVec.add_assoc, h]

private theorem bv64_add_add_eq (x : BitVec 64) (a b c : Nat)
    (h : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, h]

private theorem nat_add_le_of_eq {off w : Nat} {bs : List (BitVec 8)}
    (hbs : bs.length = 504) (h : Nat.ble (off + w) 504 = true) :
    off + w ≤ bs.length :=
  hbs ▸ Nat.le_of_ble_eq_true h

private meta def buildAb928AddrProof? (abExpr addrRaw addrVal base : Lean.Expr) (off : Nat) :
    Lean.MetaM (Option Lean.Expr) := do
  let ab0 := Lean.mkApp abExpr (Lean.mkNatLit 0)
  let v := addrVal.consumeMData
  if v.isAppOfArity ``HAdd.hAdd 6 then
    let lhs1 := v.getAppArgs[4]!.consumeMData
    let rhs1 := v.getAppArgs[5]!.consumeMData
    if ← Lean.Meta.withTransparency .reducible <| Lean.Meta.isDefEq lhs1 ab0 then
      if (← ProofLib.V4.Tactics.evalBv64Lit? rhs1) == some (928 + off) then
        return some (Lean.mkApp2 (Lean.mkConst ``bv64_add_928_off) ab0 (Lean.mkNatLit off))
    else if lhs1.isAppOfArity ``HAdd.hAdd 6 then
      let b0 := lhs1.getAppArgs[4]!.consumeMData
      let a1 := lhs1.getAppArgs[5]!.consumeMData
      if ← Lean.Meta.withTransparency .reducible <| Lean.Meta.isDefEq b0 ab0 then
        if let (some na, some nb) := (← ProofLib.V4.Tactics.evalBv64Lit? a1, ← ProofLib.V4.Tactics.evalBv64Lit? rhs1) then
          if na + nb == 928 + off then
            let hEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1])
              (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64))
              (← Lean.Meta.mkAppM ``HAdd.hAdd
                #[Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit na),
                  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit nb)])
            return some (Lean.mkAppN (Lean.mkConst ``bv64_add_add_928_off)
              #[ab0, Lean.mkNatLit na, Lean.mkNatLit nb, Lean.mkNatLit off, hEq])
  ProofLib.V4.Tactics.proveBasePlusOffEq? addrRaw base off

private meta def buildAbStoreAddrProof? (abExpr addrRaw addrVal a : Lean.Expr) (tgtOff : Nat) :
    Lean.MetaM (Option Lean.Expr) := do
  let ab0 := Lean.mkApp abExpr (Lean.mkNatLit 0)
  let v := addrVal.consumeMData
  if v.isAppOfArity ``HAdd.hAdd 6 then
    let lhs1 := v.getAppArgs[4]!.consumeMData
    let rhs1 := v.getAppArgs[5]!.consumeMData
    if ← Lean.Meta.withTransparency .reducible <| Lean.Meta.isDefEq lhs1 ab0 then
      if (← ProofLib.V4.Tactics.evalBv64Lit? rhs1) == some tgtOff then
        return some (← Lean.Meta.mkEqRefl a)
    else if lhs1.isAppOfArity ``HAdd.hAdd 6 then
      let b0 := lhs1.getAppArgs[4]!.consumeMData
      let a1 := lhs1.getAppArgs[5]!.consumeMData
      if ← Lean.Meta.withTransparency .reducible <| Lean.Meta.isDefEq b0 ab0 then
        if let (some na, some nb) := (← ProofLib.V4.Tactics.evalBv64Lit? a1, ← ProofLib.V4.Tactics.evalBv64Lit? rhs1) then
          if na + nb == tgtOff then
            let hEq := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1])
              (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64))
              (← Lean.Meta.mkAppM ``HAdd.hAdd
                #[Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit na),
                  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit nb)])
            return some (Lean.mkAppN (Lean.mkConst ``bv64_add_add_eq)
              #[ab0, Lean.mkNatLit na, Lean.mkNatLit nb, Lean.mkNatLit tgtOff, hEq])
  ProofLib.V4.Tactics.proveAddrEq? addrRaw a

local elab "prog_steps_928" _bs:term "," hbs:ident : tactic => do
  for _ in [:512] do
    if (← Lean.Elab.Tactic.getGoals).isEmpty then break
    if ← ProofLib.V4.Tactics.runWpErasedPure false true then continue
    let normOpt ← ProofLib.V4.Tactics.normalizeGoalToIpmEntails
    let okFast ← match normOpt with
      | none => pure false
      | some (ops, lhs, rhs0) =>
        let g ← Lean.Elab.Tactic.getMainGoal
        g.withContext do
          let rhs := (← Lean.Meta.whnfR rhs0.consumeMData).consumeMData
          if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then return false
          let rArgs := rhs.getAppArgs
          let envCtx := rArgs[3]!
          let cfg := rArgs[4]!
          let abExpr := rArgs[5]!
          let onExit := rArgs[6]!
          let opsExpr := rArgs[7]!
          let envExpr := rArgs[8]!
          let kExpr := rArgs[9]!
          let ops0 := (← Lean.Meta.whnfR opsExpr.consumeMData).consumeMData
          if !ops0.isAppOfArity ``List.cons 3 then return false
          let headOp := (← Lean.Meta.whnfR ops0.getAppArgs[1]!.consumeMData).consumeMData
          let restOps := ops0.getAppArgs[2]!
          let atoms := ProofLib.V4.Tactics.flattenSepConj ops lhs
          if headOp.isAppOfArity ``ProofLib.V4.Op.load 2 then
            let wExpr := (← Lean.Meta.whnfR headOp.getAppArgs[0]!.consumeMData).consumeMData
            let addrVar := headOp.getAppArgs[1]!
            let some addrIdx ← ProofLib.V4.Tactics.evalNatLit? addrVar | return false
            let some valE ← envLookupExpr? envExpr addrIdx | return false
            let valE := (← Lean.Meta.whnfR valE.consumeMData).consumeMData
            if !valE.isAppOfArity ``ProofLib.V4.Val.int 2 then return false
            let addrVal := valE.getAppArgs[1]!
            let some absOff ← extractAbOffset? abExpr addrVal | return false
            if !(928 ≤ absOff && absOff < 1432) then return false
            let off := absOff - 928
            let (isW128, wBytes) :=
              match wExpr.getAppFn.constName? with
              | some ``ProofLib.V4.MemW.w64 => (false, 8)
              | some ``ProofLib.V4.MemW.w128 => (true, 16)
              | _ => (false, 0)
            if wBytes == 0 || off + wBytes > 504 then return false
            let some hbsDecl := (← Lean.getLCtx).findFromUserName? hbs.getId | return false
            let hbsExpr := hbsDecl.toExpr
            for atom in atoms do
              if let some (base, _dq, bsE, false) ← ProofLib.V4.Tactics.matchPtsTo? ops atom then
                if (← extractAbOffset? abExpr base) == some 928 then
                  let some (frame, hPull) ← ProofLib.V4.Tactics.buildSepPullExact? ops lhs atom | continue
                  let addrRaw := Lean.mkApp (Lean.mkConst ``ProofLib.V4.Val.as64)
                    (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGet) envExpr addrVar)
                  let some hAddr ← buildAb928AddrProof? abExpr addrRaw addrVal base off | continue
                  let hBnd := Lean.mkAppN (Lean.mkConst ``nat_add_le_of_eq)
                    #[Lean.mkNatLit off, Lean.mkNatLit wBytes, bsE, hbsExpr,
                      Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
                  let loadedVal :=
                    if isW128 then
                      Lean.mkApp (Lean.mkConst ``ProofLib.V4.Val.v128)
                        (Lean.mkApp2 (Lean.mkConst ``Arm64.word128OfBytesLE) bsE (Lean.mkNatLit off))
                    else
                      Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.Val.int) (Lean.mkConst ``ProofLib.V4.W.w64)
                        (Lean.mkApp2 (Lean.mkConst ``Arm64.word64OfBytesLE) bsE (Lean.mkNatLit off))
                  let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``ProofLib.V4.Val) loadedVal envExpr
                  let contWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
                    #[ops.propTy, rArgs[1]!, Lean.mkConst ``ProofLib.V4.LeakModel.erased,
                      envCtx, cfg, abExpr, onExit, restOps, newEnv, kExpr]
                  let mv ← Lean.Meta.mkFreshExprMVar
                    (Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic lhs contWp)
                  let lemName := if isW128 then ``wpOps_load128_928_pulled else ``wpOps_load64_928_pulled
                  let pf := Lean.mkAppN (Lean.mkConst lemName)
                    #[envCtx, cfg, abExpr, onExit, addrVar, restOps, envExpr, kExpr,
                      lhs, frame, base, bsE, Lean.mkNatLit off, hPull, hAddr, hBnd, mv]
                  g.assign pf
                  Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
                  return true
            return false
          else if headOp.isAppOfArity ``ProofLib.V4.Op.store 3 then
            let wExpr := (← Lean.Meta.whnfR headOp.getAppArgs[0]!.consumeMData).consumeMData
            let addrVar := headOp.getAppArgs[1]!
            let valVar := headOp.getAppArgs[2]!
            let some addrIdx ← ProofLib.V4.Tactics.evalNatLit? addrVar | return false
            let some valIdx ← ProofLib.V4.Tactics.evalNatLit? valVar | return false
            let some addrValE ← envLookupExpr? envExpr addrIdx | return false
            let some valE ← envLookupExpr? envExpr valIdx | return false
            let addrValE := (← Lean.Meta.whnfR addrValE.consumeMData).consumeMData
            let valE := (← Lean.Meta.whnfR valE.consumeMData).consumeMData
            if !addrValE.isAppOfArity ``ProofLib.V4.Val.int 2 then return false
            let addrVal := addrValE.getAppArgs[1]!
            let some tgtOff ← extractAbOffset? abExpr addrVal | return false
            let addrRaw := Lean.mkApp (Lean.mkConst ``ProofLib.V4.Val.as64)
              (Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGet) envExpr addrVar)
            let contWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
              #[ops.propTy, rArgs[1]!, Lean.mkConst ``ProofLib.V4.LeakModel.erased,
                envCtx, cfg, abExpr, onExit, restOps, envExpr, kExpr]
            match wExpr.getAppFn.constName? with
            | some ``ProofLib.V4.MemW.w128 =>
              if !valE.isAppOfArity ``ProofLib.V4.Val.v128 1 then return false
              let vExpr := valE.getAppArgs[0]!
              for atom in atoms do
                if let some (a, lenExpr) := ProofLib.V4.Tactics.matchPtsToUninit? ops atom then
                  if (← ProofLib.V4.Tactics.evalNatLit? lenExpr) == some 16 then
                    if (← extractAbOffset? abExpr a) == some tgtOff then
                      let some (frame, hPull) ← ProofLib.V4.Tactics.buildSepPullExact? ops lhs atom | continue
                      let some hAddr ← buildAbStoreAddrProof? abExpr addrRaw addrVal a tgtOff | continue
                      let hVal ← Lean.Meta.mkEqRefl valE
                      let newPts := Lean.mkApp5 (Lean.mkConst ``AtomSep.IPM.IpmLogic.ptsTo) ops.propTy ops.logic a
                        (Lean.mkConst ``AtomSep.Dfrac.full)
                        (Lean.mkApp (Lean.mkConst ``Arm64.leBytes128) vExpr)
                      let nextLhs := Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                      let mv ← Lean.Meta.mkFreshExprMVar
                        (Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                      let pf := Lean.mkAppN (Lean.mkConst ``wpOps_store128_uninit_pulled)
                        #[envCtx, cfg, abExpr, onExit, addrVar, valVar, restOps, envExpr, kExpr,
                          lhs, frame, a, vExpr, hPull, hAddr, hVal, mv]
                      g.assign pf
                      Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
                      return true
              return false
            | some ``ProofLib.V4.MemW.w64 =>
              if !valE.isAppOfArity ``ProofLib.V4.Val.int 2 then return false
              let vExpr := valE.getAppArgs[1]!
              for atom in atoms do
                if let some (a, dq, oldBs, _) ← ProofLib.V4.Tactics.matchPtsTo? ops atom then
                  if (← extractAbOffset? abExpr a) == some tgtOff then
                    if ← ProofLib.V4.Tactics.isDfracFull dq then
                      if let some (8, hLen) ← ProofLib.V4.Tactics.inferByteListLen? oldBs then
                        let some (frame, hPull) ← ProofLib.V4.Tactics.buildSepPullExact? ops lhs atom | continue
                        let some hAddr ← buildAbStoreAddrProof? abExpr addrRaw addrVal a tgtOff | continue
                        let hAtom ← Lean.Meta.mkEqRefl atom
                        let hVal ← Lean.Meta.mkEqRefl valE
                        let newPts := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsToU64) a
                          (Lean.mkConst ``AtomSep.Dfrac.full) vExpr
                        let nextLhs := Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                        let mv ← Lean.Meta.mkFreshExprMVar
                          (Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                        let pf := Lean.mkAppN (Lean.mkConst ``wpOps_store64_full_pulled)
                          #[envCtx, cfg, abExpr, onExit, addrVar, valVar, restOps, envExpr, kExpr,
                            lhs, atom, frame, a, vExpr, oldBs, hPull, hAtom, hLen, hAddr, hVal, mv]
                        g.assign pf
                        Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
                        return true
                if let some (a, lenExpr) := ProofLib.V4.Tactics.matchPtsToUninit? ops atom then
                  if (← ProofLib.V4.Tactics.evalNatLit? lenExpr) == some 8 then
                    if (← extractAbOffset? abExpr a) == some tgtOff then
                      let some (frame, hPull) ← ProofLib.V4.Tactics.buildSepPullExact? ops lhs atom | continue
                      let some hAddr ← buildAbStoreAddrProof? abExpr addrRaw addrVal a tgtOff | continue
                      let hVal ← Lean.Meta.mkEqRefl valE
                      let newPts := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsToU64) a
                        (Lean.mkConst ``AtomSep.Dfrac.full) vExpr
                      let nextLhs := Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                      let mv ← Lean.Meta.mkFreshExprMVar
                        (Lean.mkApp4 (Lean.mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                      let pf := Lean.mkAppN (Lean.mkConst ``wpOps_store64_uninit_pulled)
                        #[envCtx, cfg, abExpr, onExit, addrVar, valVar, restOps, envExpr, kExpr,
                          lhs, frame, a, vExpr, hPull, hAddr, hVal, mv]
                      g.assign pf
                      Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
                      return true
              return false
            | _ => return false
          else
            return false
    if okFast then continue
    if ← ProofLib.V4.Tactics.runWpErasedStore true then continue
    if ← ProofLib.V4.Tactics.runWpErasedLoad true then continue
    let okRaw ← (do
      Lean.Elab.Tactic.evalTactic (← `(tactic| prog_isa_raw))
      pure true) <|> pure false
    if okRaw then continue
    if ← ProofLib.V4.Tactics.runWpErasedTerm true true then continue
    break
  ProofLib.V4.Tactics.denormalizeCurrentGoals

/-- Shared result packer for returning `.ok { key := none, state := .ekSentCt1Received s' }`. -/
private theorem ekSent_pack_res {F : ShaCompress} {m_block : BitVec 64 → Nat → SepProp}
    (outPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (bs : List (BitVec 8)) (H : SepProp) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs : bs.length = 504)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ H ⊢ ChunkedEkSentCt1ReceivedOwn m_block dst .full s'))
    (w480 : BitVec 64) (b432 b448 b496 : List (BitVec 8))
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hb496 : b496.length = 376) :
    (ptsTo outPtr .full
        (epilogueSliceBytes (word64OfBytesLE bs 496) 6#64
          (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
          (word64OfBytesLE bs 456) (word64OfBytesLE bs 448) w480
          bs b448 b496 (leBytes128 (word128OfBytesLE bs 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs 472) ++ b432)) ∗ H) ⊢
      StatesRecvResultOwn (F := F) m_block outPtr .full
        (.ok { key := none, state := .ekSentCt1Received s' }) := by
  refine pack_epilogue_result_none m_block outPtr 6#64 504 (.ekSentCt1Received s') _ bs b432 H
    (word64OfBytesLE bs 472) hout_bnd (epilogueStateBytes_length hb448 hb496 (by simp))
    (by omega) hbs hb432 ?_ ?_
  · have h0 := epilogueStateBytes_take512_off 6#64 w480 bs b448 b496 0 (by omega)
    simpa only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 504)]
      using h0
  · intro tail htail
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512]
    sep_rw [hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
    sep_cancel

/-! ## 1. Shared Unchanged Return Macro (`blk 78 → blk 174`) -/

local macro "finish_ekSent_unchanged"
    pl:ident deps:ident contracts:ident ab:ident hab:ident
    outPtr:ident selfPtr:ident msgPtr:ident dqMsg:ident dqLog:ident logVal:ident
    s:ident msg:ident H504:ident physAvail:ident slotsAvail:ident
    bs504:ident tail416:ident hout_bnd:ident hbs504_len:ident _htail416:ident
    hepoch_self:ident hselfBs:ident houtBs:ident
    h504_rec:ident hrecv_same:ident : tactic => `(tactic| (
  prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16, 3168]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  simp (discharger := omega) only [← $hselfBs:ident, take_drop_prefix_only,
    val_decodeLE_w128_slice, Nat.reduceSub,
    ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
  prog_materialize ($ab 0 + 464#64); intro b432 hb432
  prog_materialize ($ab 0 + 480#64); intro b448 hb448
  prog_materialize ($ab 0 + 512#64); intro b480 hb480
  prog_materialize ($ab 0 + 528#64); intro b496 hb496
  sep_rw [ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) b480 hb480]
  sep_rw [ptsTo_discarded_elim (($pl).atomAddr statesRecvJtAtom.id + 8#64) [0x24#8, 0x00#8]]
  rw [$hrecv_same:ident]
  refine Entails.trans ?_ (bupd_elim_blk174 $deps $contracts $ab _ _ _)
  sep_rw [ptsTo_bupd_uninit_len (addr := $outPtr) $houtBs]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have habLo_u :
      (ptsToU64 ($ab 0) .full 0#64 ∗ ptsToUninit ($ab 0 + 8#64) 424) ⊢
        |==> ptsToUninit ($ab 0) 432 := by
    prog_alloca_reclaim
  have hself_u :
      (ptsTo $selfPtr .full (leBytes64 6#64 ++ $bs504) ∗
        ptsTo ($selfPtr + 512#64) .full $tail416) ⊢ |==> ptsToUninit $selfPtr 928 := by
    have h512 : (leBytes64 6#64 ++ $bs504).length = 512 := by simp [$hbs504_len:ident]
    prog_alloca_reclaim
  refine Entails.trans ?_
    (epilogue_174_finish_ok $deps $contracts $ab $hab $outPtr $selfPtr
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE $bs504 456) (word64OfBytesLE $bs504 72)
      (word64OfBytesLE $bs504 448) (word64OfBytesLE $bs504 8) (word64OfBytesLE b480 0)
      b432 b448 b496 (leBytes128 (word128OfBytesLE $bs504 480)) _ _ _
      (.ekSentCt1Received $s) (.ok { key := none, state := .ekSentCt1Received $s })
      $H504 (MessageOwn $msgPtr $dqMsg $msg) (LogFilterOff $pl $dqLog $logVal)
      $physAvail $slotsAvail $physAvail $slotsAvail $hout_bnd hb432 hb448 hb496 (by simp)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
      habLo_u (AtomSep.bupd_intro _) hself_u
      (by
        have h := ekSent_pack_res $outPtr $s $bs504 $H504 $hout_bnd $hbs504_len $h504_rec
          (word64OfBytesLE b480 0) b432 b448 b496 hb432 hb448 hb496
        simp only [epilogueSliceBytes, Nat.zero_add, $hepoch_self:ident] at h
        exact h))
  sep_cancel))

/-! ## 2. Factored `blk 75` Continuations (`stillReceiving` & `done`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem blk75_stillReceiving_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr wSelf464 ep w400_0 w408_0 w416_0 : BitVec 64)
    (s s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (bs504' outBs : List (BitVec 8))
    (H504' msgFull extraPost selfFrame abLoRest abHiRest : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (houtBs : outBs.length = 960)
    (hbs504'_len : bs504'.length = 504)
    (hcap' : (word64OfBytesLE bs504' 0).toNat < 2 ^ 63)
    (h504'_rec : ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo dst .full bs504' ∗ H504' ⊢ ChunkedEkSentCt1ReceivedOwn m.Block dst .full s'))
    (hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter)
    (habLoRest : (abLoRest ∗ ptsToUninit (ab 0 + 160#64) 272) ⊢ |==> ptsToUninit (ab 0) 432)
    (habHiRest : (ptsToUninit (ab 0 + 928#64) 504 ∗ ptsToUninit (ab 0 + 2688#64) 16 ∗
      ptsToUninit (ab 0 + 2704#64) 16 ∗ abHiRest) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168)
    (hself_rec : selfFrame ⊢ |==> ptsToUninit selfPtr 928) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ekSentCt1Received s) (.ok { key := none, state := .ekSentCt1Received s' })
      msgFull extraPost physAvail slotsAvail 75
      [.int .w64 outPtr, .int .w64 (ab 0 + 1192#64), .int .w64 msgPtr,
       .int .w64 wSelf464, .int .w64 (ab 0 + 928#64), .int .w64 ep,
       .int .w64 (word64OfBytesLE bs504' 8), .int .w64 (word64OfBytesLE bs504' 0),
       .int .w64 (word64OfBytesLE bs504' 24)]
      (ptsTo (ab 0 + 928#64) .full bs504' ∗
       ptsToUninit (ab 0 + 160#64) 272 ∗
       ptsToU64 (ab 0 + 432#64) .full w400_0 ∗
       ptsToU64 (ab 0 + 440#64) .full w408_0 ∗
       ptsToU64 (ab 0 + 448#64) .full w416_0 ∗
       ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs504' 16) ∗
       ptsToUninit (ab 0 + 464#64) 16 ∗
       ptsToUninit (ab 0 + 480#64) 32 ∗
       ptsToUninit (ab 0 + 512#64) 8 ∗
       ptsToUninit (ab 0 + 520#64) 8 ∗
       ptsToUninit (ab 0 + 528#64) 376 ∗
       ptsToUninit (ab 0 + 904#64) 8 ∗
       ptsToUninit (ab 0 + 912#64) 16 ∗
       ptsToUninit (ab 0 + 2688#64) 16 ∗
       ptsToUninit (ab 0 + 2704#64) 16 ∗
       ptsTo outPtr .full outBs ∗
       (abLoRest ∗ abHiRest ∗ selfFrame ∗ H504' ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost)) := by
  dsimp only [StatesRecvReaches]
  prog_alloca_split (ab 0 + 160#64) into
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_928 bs504', hbs504'_len
  prog_enter; prog_steps_928 bs504', hbs504'_len
  prog_branch_false by
    exact add_lt63_ne0 (word64OfBytesLE bs504' 0) 1#64 hcap' (by decide) (by decide)
  prog_enter; prog_steps_928 bs504', hbs504'_len
  prog_enter; prog_steps_928 bs504', hbs504'_len
  simp only [BitVec.zero_or, BitVec.or_self]
  prog_materialize (ab 0 + 464#64); intro b432 hb432
  prog_materialize (ab 0 + 480#64); intro b448 hb448
  prog_materialize (ab 0 + 512#64); intro b480 hb480
  prog_materialize (ab 0 + 528#64); intro b496 hb496
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  refine Entails.trans ?_ (bupd_elim_blk174 deps contracts ab _ _ _)
  sep_rw [ptsTo_bupd_uninit_len (addr := outPtr) houtBs,
    ptsTo_bupd_uninit_len (addr := ab 0 + 928#64) hbs504'_len,
    ptsTo_bupd_uninit_16_any (ab 0 + 2688#64),
    reclaim_17x16_ab160 ab]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE bs504' 456) (word64OfBytesLE bs504' 72)
      (word64OfBytesLE bs504' 448) (word64OfBytesLE bs504' 8) (word64OfBytesLE b480 0)
      b432 b448 b496 (leBytes128 (word128OfBytesLE bs504' 480)) _ _ _
      (.ekSentCt1Received s) (.ok { key := none, state := .ekSentCt1Received s' })
      H504' msgFull extraPost
      physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 (by simp)
      hpa' hsa' habLoRest habHiRest hself_rec ?_)
  · sep_cancel
  · have h := ekSent_pack_res outPtr s' bs504' H504' hout_bnd hbs504'_len h504'_rec
      (word64OfBytesLE b480 0) b432 b448 b496 hb432 hb448 hb496
    simp only [epilogueSliceBytes, Nat.zero_add] at h
    exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem blk75_done_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr wSelf464 ep w400_0 w408_0 w416_0 : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (nhr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (sec : CryptoVerification.LibsignalSpqrV1.EpochSecret)
    (bsDone bs456 bs32 outBs : List (BitVec 8))
    (Hnhr Hsec msgFull selfFrame abLoRest abHiRest : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (houtBs : outBs.length = 960)
    (hbsDone_len : bsDone.length = 504)
    (hbs456_len : bs456.length = 456)
    (hw0_done : word64OfBytesLE bsDone 0 = vecNoneNicheWord)
    (hnhr_slice : List.take 456 (List.drop 8 bsDone) = bs456)
    (hsec_slice :
      leBytes64 (word64OfBytesLE bsDone 464) ++
        (leBytes64 (word64OfBytesLE bsDone 472) ++
          leBytes128 (word128OfBytesLE bsDone 480)) = bs32)
    (hnhr_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ Hnhr ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full nhr.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full nhr.receiving_hdr))
    (hsec_rec : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
      (ptsTo dst .full bs32 ∗ Hsec ⊢ OptEpochSecretOwn m.Block dst .full (some sec)))
    (hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter)
    (habLoRest : (abLoRest ∗ ptsToUninit (ab 0 + 160#64) 272) ⊢ |==> ptsToUninit (ab 0) 432)
    (habHiRest : (ptsToUninit (ab 0 + 928#64) 504 ∗ ptsToUninit (ab 0 + 2688#64) 16 ∗
      ptsToUninit (ab 0 + 2704#64) 16 ∗ abHiRest) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168)
    (hself_rec : selfFrame ⊢ |==> ptsToUninit selfPtr 928) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ekSentCt1Received s) (.ok { key := some sec, state := .noHeaderReceived nhr })
      msgFull (LogFilterOff pl dqLog logVal) physAvail slotsAvail 75
      [.int .w64 outPtr, .int .w64 (ab 0 + 1192#64), .int .w64 msgPtr,
       .int .w64 wSelf464, .int .w64 (ab 0 + 928#64), .int .w64 ep,
       .int .w64 (word64OfBytesLE bsDone 8), .int .w64 (word64OfBytesLE bsDone 0),
       .int .w64 (word64OfBytesLE bsDone 24)]
      (ptsTo (ab 0 + 928#64) .full bsDone ∗
       ptsToUninit (ab 0 + 160#64) 272 ∗
       ptsToU64 (ab 0 + 432#64) .full w400_0 ∗
       ptsToU64 (ab 0 + 440#64) .full w408_0 ∗
       ptsToU64 (ab 0 + 448#64) .full w416_0 ∗
       ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bsDone 16) ∗
       ptsToUninit (ab 0 + 464#64) 16 ∗
       ptsToUninit (ab 0 + 480#64) 32 ∗
       ptsToUninit (ab 0 + 512#64) 8 ∗
       ptsToUninit (ab 0 + 520#64) 8 ∗
       ptsToUninit (ab 0 + 528#64) 376 ∗
       ptsToUninit (ab 0 + 904#64) 8 ∗
       ptsToUninit (ab 0 + 912#64) 16 ∗
       ptsToUninit (ab 0 + 2688#64) 16 ∗
       ptsToUninit (ab 0 + 2704#64) 16 ∗
       ptsTo outPtr .full outBs ∗
       LogFilterOff pl dqLog logVal ∗
       (abLoRest ∗ abHiRest ∗ selfFrame ∗ Hnhr ∗ Hsec ∗ msgFull ∗ m.Heap physAfter slotsAfter)) := by
  dsimp only [StatesRecvReaches]
  prog_alloca_split (ab 0 + 160#64) into
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_928 bsDone, hbsDone_len
  prog_enter; prog_steps_928 bsDone, hbsDone_len
  prog_branch_true by rw [hw0_done]; decide
  v5_open_log_filter pl, dqLog, logVal, hlog_le
  prog_enter; prog_steps_block
  rename_i v_u hv_u
  obtain ⟨u64, hu64⟩ := val_eq_64 hv_u
  rw [hu64]
  prog_branch_true by exact logFilterOff_ule2 hlog_le
  prog_enter; prog_steps_928 bsDone, hbsDone_len
  prog_enter; prog_steps_928 bsDone, hbsDone_len
  prog_materialize (ab 0 + 480#64); intro b448 hb448
  prog_materialize (ab 0 + 512#64); intro b480 hb480
  prog_materialize (ab 0 + 528#64); intro b496 hb496
  prog_materialize (ab 0 + 912#64); intro b880 hb880
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
  refine Entails.trans ?_ (bupd_elim_blk174 deps contracts ab _ _ _)
  sep_rw [ptsTo_bupd_uninit_len (addr := outPtr) houtBs,
    ptsTo_bupd_uninit_len (addr := ab 0 + 928#64) hbsDone_len,
    ptsTo_bupd_uninit_16_any (ab 0 + 2688#64),
    ptsTo_bupd_uninit_16_any (ab 0 + 2704#64),
    reclaim_17x16_ab160 ab]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
      (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16) (word64OfBytesLE b480 0)
      (leBytes128 (word128OfBytesLE bsDone 480)) b448 b496 b880 _ _ _
      (.ekSentCt1Received s) (.ok { key := some sec, state := .noHeaderReceived nhr })
      (Hnhr ∗ Hsec) msgFull (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAfter slotsAfter hout_bnd (by simp) hb448 hb496 hb880
      hpa' hsa' habLoRest habHiRest hself_rec ?_)
  · sep_cancel
  · have hstate : ∀ (w34 : BitVec 64),
        (ptsTo outPtr .full
          (epilogueSliceBytes u64 7#64
            w34 (word64OfBytesLE bsDone 472) (word64OfBytesLE bsDone 456)
            (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0)
            bsDone b448 b496 b880 8) ∗ Hnhr) ⊢
          StatesOwn m.Block outPtr .full (.noHeaderReceived nhr) := fun w34 => by
      let stBytes := epilogueSliceBytes u64 7#64
        w34 (word64OfBytesLE bsDone 472) (word64OfBytesLE bsDone 456)
        (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0)
        bsDone b448 b496 b880 8
      have hst_len : stBytes.length = 928 := epilogueStateBytes_length hb448 hb496 hb880
      have hst_pref := epilogueStateBytes_take464_off 7#64 u64 w34
        (word64OfBytesLE bsDone 472) (word64OfBytesLE bsDone 456)
        (word64OfBytesLE b480 0) bsDone b448 b496 b880 8 (by omega)
      rw [hnhr_slice] at hst_pref
      refine pack_tagged_statesOwn m.Block outPtr 7#64 456 (.noHeaderReceived nhr) stBytes
        bs456 Hnhr hst_len (by omega) hbs456_len
        (by simpa only [stBytes, Nat.reduceAdd] using hst_pref) ?_
      dsimp only [StatesOwn]
      refine Entails.trans ?_ (sepExists_intro _ (stBytes.drop (8 + 456)))
      refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
      have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
      rw [h464]
      have hrec := hnhr_rec (outPtr + 8#64)
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
      simp only [BitVec.add_assoc] at hrec ⊢
      sep_rw [hrec]; sep_cancel
    have hopt : (ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 (word64OfBytesLE bsDone 464) ++
          (leBytes64 (word64OfBytesLE bsDone 472) ++
            leBytes128 (word128OfBytesLE bsDone 480))) ∗ Hsec) ⊢
        OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full (some sec) := by
      rw [hsec_slice]
      exact hsec_rec (outPtr + 0x3a0#64)
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 32) (by omega))
    simp only [epilogueSliceBytes, Nat.reduceAdd] at hstate
    dsimp only [StatesRecvResultOwn]
    have hst := hstate wSelf464
    sep_rw [hst, hopt]; sep_cancel

/-! ## 3. Arm 4 (`EkSentCt1Received`, tag `6`, `blk 6`) -/

set_option maxHeartbeats 800000 in
/-- Arm 4 (`EkSentCt1Received`): `States::recv` via VDec (`blk 6`). -/
theorem arm_ekSentCt1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ekSentCt1Received s))
    (hrk : StatesRootKeyMaxOk (.ekSentCt1Received s) ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ekSentCt1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekSentCt1Received s))
        (statesRecvSlotsNeed deps contracts (.ekSentCt1Received s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [sepConj_assoc, AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd,
    hself_nn, hself_al, hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail.length = 416⌝ ∗
      ptsToU64 selfPtr .full 6#64 ∗ ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 0x200#64) .full tail) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail416 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail416⟩ => ?_
  sep_rw [open_chunkedEkSentCt1ReceivedOwn m.Block s (selfPtr + 8#64)]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs504 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H504 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs504_len, _hcap_self, hepoch_self, h504_rec⟩ => ?_
  have hjt_slice :
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 8#64) .discarded [0x24#8, 0x00#8] := by
    have hsub := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id)
      statesRecvJtAtom.bytes 8 2
      (by rw [statesRecvJtAtom_bytes_len]; omega)
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 8).take 2 = [0x24#8, 0x00#8] := by decide +kernel
    simpa only [heq] using hsub
  sep_rw [hjt_slice]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 3632]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 6#64 ∗ ptsTo (selfPtr + 8#64) .full bs504) =
      ptsTo selfPtr .full (leBytes64 6#64 ++ bs504) := by
    rw [ptsTo_append (by simp [hbs504_len]), AtomSep.Pure.leBytes64_length]
    rfl
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 6#64 ++ bs504) = selfBs
  have hselfBs_len : selfBs.length = 512 := by rw [← hselfBs]; simp [hbs504_len]
  prog_materialize outPtr; intro outBs houtBs
  prog_steps_block
  simp (discharger := omega) only [← hselfBs,
    take_drop_prefix_only, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64,
    ptsTo_leBytes64_eq_u64, hepoch_self]
  rw [hselfBs]
  by_cases heq : msg.epoch = s.uc.epoch
  · prog_branch_true by rw [heq]; simp [BitVec.ule]
    by_cases hct2 : ∃ c, msg.payload = .ct2 c
    · rcases hct2 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ p0, ∃ₛ p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ekSentCt1Received s) msg =
          match s.recv_ct2_chunk K msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .ekSentCt1Received s' }
          | .ok (.done (nhr, sec)) =>
              .ok { key := some sec, state := .noHeaderReceived nhr } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
        cases s.recv_ct2_chunk K msg.epoch c with
        | error _ => rfl
        | ok r => cases r with | stillReceiving _ => rfl | done p => cases p; rfl
      have hnp_inner : !(s.recv_ct2_chunk K msg.epoch c).isPanic = true := by
        rw [hrecv_unfold] at hnp
        cases h0 : s.recv_ct2_chunk K msg.epoch c with
        | error _ => rw [h0] at hnp; exact hnp
        | ok _ => rfl
      prog_enter; prog_steps_block
      rw [← hselfBs]
      sep_rw [← hself_join]
      prog_alloca_split (ab 0 + 464#64) into
        [16, 32, 8, 8, 376, 8, 16, 504, 376, 504, 376, 16, 16, 1376]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter; prog_steps_block
      apply wpOps_call_memcpy .full (ab 0 + 1808#64) (selfPtr + 8#64) 504 bs504
        hbs504_len (hab_ab_bnd hab 1808 504 (by omega))
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))
      · rfl
      · sep_frame; exact Entails.rfl
      · sep_rw [h504_rec (ab 0 + 1808#64) (hab_ab_bnd hab 1808 504 (by omega))]
        prog_steps_block
        apply wpOps_call_v5_void_args (nArgs := 4)
          (abi := ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block
            (ab 0 + 928#64) (ab 0 + 1808#64) (msgPtr + 10#64) dqMsg s msg.epoch c
            physAvail slotsAvail (contracts.ekSentCt1PN s) (contracts.ekSentCt1SlN s)
            contracts.ekSentCt1SN)
          (xs := [ab 0 + 928#64, ab 0 + 1808#64, msg.epoch, msgPtr + 10#64])
          (Q := ptsToUninit (ab 0 + 928#64) 0x1f8 ∗
            ChunkedEkSentCt1ReceivedOwn m.Block (ab 0 + 1808#64) .full s ∗
            ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail)
        · exact ⟨ab 0 + 928#64, ab 0 + 1808#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
            physAvail, slotsAvail, rfl⟩
        · rfl
        · rfl
        · dsimp only [ekSentCt1RecvRecvCt2ChunkSpec,
            LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
            List.getD_cons_zero, List.getD_cons_succ]
          simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf,
            StatesRootKeyMaxOk] at hphys hslots hwf hrk
          exact pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf, hrk,
              hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 0x1f8 (by omega),
              hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x1f8 (by omega),
              add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
              by omega, by omega⟩ Entails.rfl
        · sep_frame; exact Entails.rfl
        · dsimp only [ekSentCt1RecvRecvCt2ChunkSpec]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsAfter => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
          have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤
              physAfter := by simp only [statesRecvPhysNeed]; omega
          have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤
              slotsAfter := by simp only [statesRecvSlotsNeed]; omega
          have hself_rec :
              (ptsToU64 selfPtr .full 6#64 ∗ ptsTo (selfPtr + 8#64) .full bs504 ∗
                ptsTo (selfPtr + 512#64) .full tail416) ⊢ |==> ptsToUninit selfPtr 928 :=
            reclaim_self_tag_bs_tail selfPtr 6#64 504 416 bs504 tail416 hbs504_len htail416 rfl
          rw [hrecv_unfold]
          cases hres : s.recv_ct2_chunk K msg.epoch c with
          | error e =>
            cases e with
            | panic p =>
              rw [hres] at hnp_inner
              simp [StatesResult.isPanic,
                CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
            | err err =>
              dsimp only [EkSentCt1RecvCt2ResOwn]
              rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
              refine sepExists_elim fun tail472 => ?_
              rw [sepConj_assoc, sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨_, htail472⟩ => ?_
              sep_rw [open_spqrErrorOwn (ab 0 + 928#64 + 8#64) err]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun w0 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun w1 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun w2 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rerr => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpackErr => ?_
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              prog_steps_block
              sep_rw [ptsTo_split_out960_w64_4 outPtr outBs houtBs]
              have hout0 : (outBs.take 8).length = 8 := by simp [houtBs]
              have hout8 : ((outBs.drop 8).take 8).length = 8 := by simp [houtBs]
              have hout16 : ((outBs.drop 16).take 8).length = 8 := by simp [houtBs]
              have hout24 : ((outBs.drop 24).take 8).length = 8 := by simp [houtBs]
              have htail928 : (outBs.drop 32).length = 928 := by simp [houtBs]
              prog_branch_true by decide
              prog_enter; prog_steps_block
              prog_enter; prog_steps_block
              simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
              sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 6#8 c p0 p1 hmsg_bnd hp0 hp1
                (.inr (.inr (.inr (.inr ⟨hpay, rfl⟩))))]
              sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 8#64) [0x24#8, 0x00#8]]
              sep_rw [ptsTo_bupd_uninit_len (addr := ab 0 + 960#64) htail472, hself_rec]
              have hpackE := hpackErr (outPtr + 8#64)
                (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackE
              sep_rw [hpackE]
              prog_alloca_reclaim
              refine Entails.trans ?_ (sepExists_intro _ physAfter)
              refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
              refine pure_sepConj_intro_left ⟨hpa', hsa'⟩ ?_
              dsimp only [StatesRecvResultOwn]
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (outBs.drop 32)))
              refine Entails.trans ?_ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨hout_bnd, htail928⟩ Entails.rfl))
              sep_cancel
          | ok res =>
            cases res with
            | stillReceiving s' =>
              dsimp only [EkSentCt1RecvCt2ResOwn]
              rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              sep_rw [open_chunkedEkSentCt1ReceivedOwn m.Block s' (ab 0 + 928#64)]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs504' => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H504' => ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hbs504'_len, hcap', _hep', h504'_rec⟩ => ?_
              prog_steps_928 bs504', hbs504'_len
              prog_branch_false by
                exact add_lt63_ne0 (word64OfBytesLE bs504' 0) 2#64 hcap' (by decide) (by decide)
              sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 6#8 c p0 p1 hmsg_bnd hp0 hp1
                (.inr (.inr (.inr (.inr ⟨hpay, rfl⟩))))]
              sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 8#64) [0x24#8, 0x00#8]]
              prog_alloca_split (ab 0 + 8#64) into [152, 272]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have habLoRest :
                  ((ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 152) ∗
                    ptsToUninit (ab 0 + 160#64) 272) ⊢ |==> ptsToUninit (ab 0) 432 := by
                prog_alloca_reclaim
              have habHiRest :
                  (ptsToUninit (ab 0 + 928#64) 504 ∗ ptsToUninit (ab 0 + 2688#64) 16 ∗
                    ptsToUninit (ab 0 + 2704#64) 16 ∗
                    (ptsToUninit (ab 0 + 1432#64) 376 ∗ ptsToUninit (ab 0 + 1808#64) 504 ∗
                      ptsToUninit (ab 0 + 2312#64) 376 ∗ ptsToUninit (ab 0 + 2720#64) 1376)) ⊢
                    |==> ptsToUninit (ab 0 + 928#64) 3168 := by
                prog_alloca_reclaim
              refine Entails.trans ?_
                (blk75_stillReceiving_ok deps contracts ab hab outPtr selfPtr msgPtr
                  (word64OfBytesLE bs504 464) msg.epoch
                  (word64OfBytesLE bs504 456) (word64OfBytesLE bs504 72)
                  (word64OfBytesLE bs504 448)
                  s s' bs504' outBs H504' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
                  _ _ _ physAvail slotsAvail physAfter slotsAfter
                  hout_bnd houtBs hbs504'_len hcap' h504'_rec hpa' hsa'
                  habLoRest habHiRest hself_rec)
              sep_cancel
            | done p =>
              rcases p with ⟨nhr, sec⟩
              dsimp only [EkSentCt1RecvCt2ResOwn]
              rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
              refine sepExists_elim fun tail8 => ?_
              rw [sepConj_assoc, sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨_, htail8, _⟩ => ?_
              sep_rw [show (UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 928#64 + 8#64) .full nhr.uc ∗
                  PolyDecoderOwn m.Block (ab 0 + 928#64 + 0x40#64) .full nhr.receiving_hdr) ⊢
                  UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 936#64) .full nhr.uc ∗
                  PolyDecoderOwn m.Block (ab 0 + 936#64 + 0x38#64) .full nhr.receiving_hdr by
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl]
              sep_rw [open_noHeaderReceivedOwn m.Block nhr (ab 0 + 936#64)]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs456 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hnhr => ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hbs456_len, _hcap_nhr, _hep_nhr, hnhr_rec⟩ => ?_
              sep_rw [open_epochSecretOwn m.Block sec (ab 0 + 928#64 + 0x1d0#64)]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs32 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hsec => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs32_len, hsec_rec⟩ => ?_
              let bsDone := leBytes64 vecNoneNicheWord ++ (bs456 ++ (bs32 ++ tail8))
              have hbsDone_len : bsDone.length = 504 := by simp [bsDone, hbs456_len, hbs32_len, htail8]
              have hjoinDone :
                  (ptsToU64 (ab 0 + 928#64) .full vecNoneNicheWord ∗
                    ptsTo (ab 0 + 936#64) .full bs456 ∗
                    ptsTo (ab 0 + 928#64 + 0x1d0#64) .full bs32 ∗
                    ptsTo (ab 0 + 928#64 + 0x1f0#64) .full tail8) ⊢
                  ptsTo (ab 0 + 928#64) .full bsDone := by
                dsimp only [bsDone]
                rw [ptsTo_append (by simp [hbs456_len, hbs32_len, htail8]),
                    ptsTo_append (by simp [hbs456_len, hbs32_len, htail8]),
                    ptsTo_append (by simp [hbs32_len, htail8])]
                have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
                have h456 : BitVec.ofNat 64 bs456.length = 456#64 := by rw [hbs456_len]
                have h32 : BitVec.ofNat 64 bs32.length = 32#64 := by rw [hbs32_len]
                rw [h8, h456, h32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                change _ ⊢ ptsToU64 (ab 0 + 928#64) .full vecNoneNicheWord ∗ _; sep_perm
              sep_rw [hjoinDone]
              have hw0_done : word64OfBytesLE bsDone 0 = vecNoneNicheWord := by
                rw [← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bsDone 0]
                have htk : AtomSep.Pure.readSlice bsDone 0 8 = leBytes64 vecNoneNicheWord := by
                  dsimp only [bsDone, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
                rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
              generalize hbsDoneV : bsDone = bsDoneV
              have hbsDoneV_len : bsDoneV.length = 504 := by rw [← hbsDoneV]; exact hbsDone_len
              have hw0_doneV : word64OfBytesLE bsDoneV 0 = vecNoneNicheWord := by
                rw [← hbsDoneV]; exact hw0_done
              prog_steps_928 bsDoneV, hbsDoneV_len
              prog_branch_false by rw [hw0_doneV]; decide
              sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 6#8 c p0 p1 hmsg_bnd hp0 hp1
                (.inr (.inr (.inr (.inr ⟨hpay, rfl⟩))))]
              sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 8#64) [0x24#8, 0x00#8]]
              prog_alloca_split (ab 0 + 8#64) into [152, 272]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have habLoRest :
                  ((ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 152) ∗
                    ptsToUninit (ab 0 + 160#64) 272) ⊢ |==> ptsToUninit (ab 0) 432 := by
                prog_alloca_reclaim
              have habHiRest :
                  (ptsToUninit (ab 0 + 928#64) 504 ∗ ptsToUninit (ab 0 + 2688#64) 16 ∗
                    ptsToUninit (ab 0 + 2704#64) 16 ∗
                    (ptsToUninit (ab 0 + 1432#64) 376 ∗ ptsToUninit (ab 0 + 1808#64) 504 ∗
                      ptsToUninit (ab 0 + 2312#64) 376 ∗ ptsToUninit (ab 0 + 2720#64) 1376)) ⊢
                    |==> ptsToUninit (ab 0 + 928#64) 3168 := by
                prog_alloca_reclaim
              have hnhr_slice : List.take 456 (List.drop 8 bsDoneV) = bs456 := by
                rw [← hbsDoneV]; dsimp only [bsDone]
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                    show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
                exact List.take_left' (by omega)
              have hsec_slice :
                  leBytes64 (word64OfBytesLE bsDoneV 464) ++
                    (leBytes64 (word64OfBytesLE bsDoneV 472) ++
                      leBytes128 (word128OfBytesLE bsDoneV 480)) = bs32 := by
                rw [← hbsDoneV]
                rw [leBytes64_word64OfBytesLE_eq_take_drop bsDone 464 (by omega),
                    leBytes64_word64OfBytesLE_eq_take_drop bsDone 472 (by omega),
                    leBytes128_word128OfBytesLE_eq_readSlice bsDone 480 (by omega),
                    slice_append_contig bsDone (by omega) (by omega),
                    slice_append_contig bsDone (by omega) (by omega)]
                dsimp only [bsDone]
                rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                    show 464 - (leBytes64 vecNoneNicheWord).length = 456 by simp,
                    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                    show 456 - bs456.length = 0 by omega, List.drop_zero]
                exact List.take_left' (by omega)
              refine Entails.trans ?_
                (blk75_done_ok deps contracts ab hab outPtr selfPtr msgPtr
                  (word64OfBytesLE bs504 464) msg.epoch
                  (word64OfBytesLE bs504 456) (word64OfBytesLE bs504 72)
                  (word64OfBytesLE bs504 448)
                  dqLog logVal s nhr sec bsDoneV bs456 bs32 outBs
                  Hnhr Hsec (MessageOwn msgPtr dqMsg msg) _ _ _
                  physAvail slotsAvail physAfter slotsAfter
                  hout_bnd houtBs hbsDoneV_len hbs456_len hw0_doneV hnhr_slice hsec_slice
                  hnhr_rec hsec_rec hpa' hsa' habLoRest habHiRest hself_rec)
              sep_cancel
    · have hne_ct2 : ∀ c, msg.payload ≠ .ct2 c := fun c h => hct2 ⟨c, h⟩
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 6#8)
        (by cases h : msg.payload <;> simp_all)]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tag => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rmsg => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag6, hclose_msg⟩ => ?_
      prog_enter; prog_steps_block
      have hne6_bv : (BitVec.zeroExtend 32 tag != 6#32) = true := by
        simp only [bne_iff_ne]
        intro h; apply htag6
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_true by exact hne6_bv
      sep_rw [hclose_msg]
      have hrecv_same : States.recv K (.ekSentCt1Received s) msg =
          .ok { key := none, state := .ekSentCt1Received s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct2 c => exact absurd hpay (hne_ct2 c)
        | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct1 _ =>
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch,
            hgt_f, hlt_f, hpay]
      finish_ekSent_unchanged pl deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg H504 physAvail slotsAvail bs504 tail416 hout_bnd hbs504_len htail416
        hepoch_self hselfBs houtBs h504_rec hrecv_same
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_true by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      have hrecv_same : States.recv K (.ekSentCt1Received s) msg =
          .ok { key := none, state := .ekSentCt1Received s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by simp only [BitVec.lt_def] at hlt ⊢; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch,
          hgt_f, hlt]
      finish_ekSent_unchanged pl deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg H504 physAvail slotsAvail bs504 tail416 hout_bnd hbs504_len htail416
        hepoch_self hselfBs houtBs h504_rec hrecv_same
    · have hgt : s.uc.epoch < msg.epoch := by
        simp only [BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hgt_n : s.uc.epoch.toNat < msg.epoch.toNat := by simpa [BitVec.lt_def] using hgt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      have hrecv_err : States.recv K (.ekSentCt1Received s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, hgt]
      rw [hrecv_err]
      rw [← hselfBs]
      sep_rw [← hself_join]
      sep_rw [h504_rec (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))]
      sep_rw [ptsTo_split_out960_err outPtr outBs houtBs]
      have hout0 : (outBs.take 8).length = 8 := by simp [houtBs]
      have hout8 : ((outBs.drop 8).take 1).length = 1 := by simp [houtBs]
      have hout16 : ((outBs.drop 16).take 8).length = 8 := by simp [houtBs]
      have hpad7 : ((outBs.drop 9).take 7).length = 7 := by simp [houtBs]
      have hpad8 : ((outBs.drop 24).take 8).length = 8 := by simp [houtBs]
      have htail928 : (outBs.drop 32).length = 928 := by simp [houtBs]
      prog_enter
      prog_steps 3
      have hab_all :
          (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424 ∗
            ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs504 456) ∗
            ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs504 72) ∗
            ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs504 448) ∗
            ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs504 8) ∗
            ptsToUninit (ab 0 + 464#64) 3632) ⊢ |==> ptsToUninit (ab 0) 4096 := by
        prog_alloca_reclaim
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424 ∗
          ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs504 456) ∗
          ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs504 72) ∗
          ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs504 448) ∗
          ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs504 8) ∗
          ptsToUninit (ab 0 + 464#64) 3632) ∗ _)
        (bupd_apply_before_store hab_all ?_)
      prog_steps_block
      apply wpTerm_tailCall_v5_void_args (nArgs := 1)
        (abi := dropGlueSpec m.Heap (selfPtr + 8#64) 0x1f8
          (ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropEkSentCt1RecvSN)
        (xs := [selfPtr + 8#64])
        (Q := ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s ∗ m.Heap physAvail slotsAvail)
        hab
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · rfl
      · rfl
      · dsimp only [dropGlueSpec, LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
          List.getD_cons_zero]
        exact pure_sepConj_intro_left
          ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1f8) (by omega)⟩ Entails.rfl
      · sep_frame; exact Entails.rfl
      · dsimp only [dropGlueSpec, statesRecvTailPost]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa => ?_
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
          ptsTo_leBytes64_eq_u64]
        sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 8#64) [0x24#8, 0x00#8]]
        have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
          ((outBs.drop 9).take 7) ((outBs.drop 24).take 8) (outBs.drop 32)
          hout_bnd hpad7 hpad8 htail928
        sep_rw [herr]
        have hself_err :
            (ptsToU64 selfPtr .full 6#64 ∗ ptsToUninit (selfPtr + 8#64) 504 ∗
              ptsTo (selfPtr + 512#64) .full tail416) ⊢ |==> ptsToUninit selfPtr 928 :=
          reclaim_self_after_drop selfPtr 6#64 504 416 tail416 htail416 rfl
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfPtr .full 6#64 ∗ ptsToUninit (selfPtr + 8#64) 504 ∗
            ptsTo (selfPtr + 512#64) .full tail416) ∗ _) ?_
        refine AtomSep.goal_bupd_trans _ _ _
          (Entails.trans (sepConj_mono_left _ hself_err) (AtomSep.bupd_frame_r _ _)) ?_
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
        sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1
