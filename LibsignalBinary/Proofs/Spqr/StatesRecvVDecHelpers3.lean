/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrStatesRecvDecomp -- proof-setup: allow-public-import
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public meta import Lean
import ProofLib.Sep.Focus
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers

/-!
# Shared VDec Slice-Load Tactics, Epilogues, & Ownership Openers for `States::recv` (`StatesRecvVDecHelpers3`)

Shared infrastructure for Arms 4 (`EkSentCt1Received`), 5 (`NoHeaderReceived`),
9 (`Ct1Acknowledged`), and 7 (`Ct1Sampled`):
- `wpOps_loadQ_slice_off` / `wpOps_loadPairQ_slice_off` + `ir_step_slice_q` / `ir_steps_all`
  for non-destructive arbitrary-offset (including overlapping) 128/256-bit loads from flat `ptsTo`;
- shared `statesRecv_lift_spec`, `epilogue_163_raw_ok`, and `blk104_err_ok`;
- niche-word/cap-bound openers for `AuthenticatorOwn`, `SpqrErrorOwn`, `EpochSecretOwn`,
  `ChunkedEkSentCt1ReceivedOwn`, `NoHeaderReceived`, `HeaderReceived`, and `Ct1Acknowledged`;
- offset-parameterized `epilogueStateBytes_take{464,488,512,536}_off` slice collapse lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_comm
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  PtsToFocusedRest ptsTo_focus_eq
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (
  AllocaId AllocaBaseOk Val Op CalleeEnv IRReaches wpOps envGet
  wpOps_loadQ wpOps_loadPairQ
)
open VDec.Lift (abiCallSpec FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States Message MessagePayload EpochSecret Error spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn AuthenticatorOwn SpqrByteVecOwn PolyDecoderOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn ChunkedEkSentCt1ReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (statesRecvMaxCalleeSN)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv statesRecv_lift_abi
  EpilogueOut epilogueStateBytes epilogueOut_to_raw
  ptsTo_discarded_elim
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (
  take_append_left slice_cons_right
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (slice_append_contig)

/-! ## 1. Arbitrary-Offset `loadQ` / `loadPairQ` Slice Combinators & `ir_steps_all` Tactic -/

theorem word128OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) (_h : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have hlo : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 0 8 = AtomSep.Pure.readSlice bs off 8 := by
      simp [AtomSep.Pure.readSlice, List.take_take]
    rw [← VDec.IR.word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 0,
        h8, VDec.IR.word64OfBytesLE_readSlice bs off]
  have hhi : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 = word64OfBytesLE bs (off + 8) := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 8 8 = AtomSep.Pure.readSlice bs (off + 8) 8 := by
      simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
    rw [← VDec.IR.word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 8,
        h8, VDec.IR.word64OfBytesLE_readSlice bs (off + 8)]
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem wpOps_loadQ_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.v128 (word128OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.loadQ addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 16).length = 16 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_loadQ (dq := dq) hlen (R := PtsToFocusedRest base dq fullBs off 16 ∗ R) ?_ ?_
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · rw [word128OfBytesLE_readSlice fullBs off hbnd]
    refine VDec.IR.wpOps_conseq (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd).symm))) hnext

theorem wpOps_loadPairQ_slice_off {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.v128 (word128OfBytesLE fullBs (off + 16)) ::
        .v128 (word128OfBytesLE fullBs off) :: env)
      (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.loadPairQ addrIdx :: rest) env P k := by
  have hlen : (AtomSep.Pure.readSlice fullBs off 32).length = 32 := AtomSep.Pure.readSlice_length hbnd
  refine wpOps_loadPairQ (dq := dq) hlen (R := PtsToFocusedRest base dq fullBs off 32 ∗ R) ?_ ?_
  · exact Entails.trans hent (Entails.trans
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
  · have htk : (AtomSep.Pure.readSlice fullBs off 32).take 16 = AtomSep.Pure.readSlice fullBs off 16 := by
      simp [AtomSep.Pure.readSlice, List.take_take]
    have hdr : (AtomSep.Pure.readSlice fullBs off 32).drop 16 = AtomSep.Pure.readSlice fullBs (off + 16) 16 := by
      simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop]
    rw [htk, hdr, word128OfBytesLE_readSlice fullBs off (by omega),
        word128OfBytesLE_readSlice fullBs (off + 16) (by omega)]
    refine VDec.IR.wpOps_conseq (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq haddr hbnd).symm))) hnext

private meta def qSepPropTy : Lean.Expr := Lean.mkConst ``AtomSep.SepProp
private meta def qMkSepConj (a b : Lean.Expr) : Lean.Expr := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a b
private meta def qMkEqRefl (ty a : Lean.Expr) : Lean.Expr := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) ty a
private meta def qMkEqSymm (ty a b h : Lean.Expr) : Lean.Expr := Lean.mkApp4 (Lean.mkConst ``Eq.symm [Lean.Level.one]) ty a b h

private meta partial def qCollectAtoms (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : Array Lean.Expr :=
  let e0 := e.cleanupAnnotations
  if e0.isAppOfArity ``AtomSep.sepConj 2 then
    qCollectAtoms (e0.getArg! 1) (qCollectAtoms (e0.getArg! 0) acc)
  else
    acc.push e

private meta partial def qPullFirstMatching (P : Lean.Expr) (pred : Lean.Expr → Bool) :
    Option (Lean.Expr × Option Lean.Expr × Lean.Expr) :=
  let P0 := P.cleanupAnnotations
  if pred P0 then
    some (P, none, qMkEqRefl qSepPropTy P)
  else if P0.isAppOfArity ``AtomSep.sepConj 2 then
    let a := P0.getArg! 0
    let b := P0.getArg! 1
    match qPullFirstMatching a pred with
    | some (t, none, _) => some (t, some b, qMkEqRefl qSepPropTy P)
    | some (t, some rA, hA) =>
      some (t, some (qMkSepConj rA b), Lean.mkApp5 (Lean.mkConst ``VDec.IR.sepConj_pull_left) a t rA b hA)
    | none =>
      match qPullFirstMatching b pred with
      | some (t, none, _) =>
        some (t, some a, Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj_comm) a t)
      | some (t, some rB, hB) =>
        some (t, some (qMkSepConj a rB), Lean.mkApp5 (Lean.mkConst ``VDec.IR.sepConj_pull_right_mid) a b t rB hB)
      | none => none
  else none

private meta def qGetNatLit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def qGetBv64Lit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    qGetNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    match (e.getArg! 1).cleanupAnnotations with
    | .lit (.natVal n) => some (n % 2 ^ 64)
    | _ => none
  else none

private meta partial def qSplitConstOff (e : Lean.Expr) : Lean.MetaM (Lean.Expr × BitVec 64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    if let some n := qGetBv64Lit? rhs then
      let (root, o) ← qSplitConstOff lhs
      return (root, o + BitVec.ofNat 64 n)
    if let some n := qGetBv64Lit? lhs then
      let (root, o) ← qSplitConstOff rhs
      return (root, o + BitVec.ofNat 64 n)
  return (e, 0#64)

private meta def qReduceValProj (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut thms : Lean.Meta.SimpTheorems := {}
  for decl in #[``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.reverse, ``List.reverseAux, ``List.append] do
    thms ← thms.addDeclToUnfold decl
  let cfg : Lean.Meta.Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  let ctx ← Lean.Meta.Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
  let (e', _) ← Lean.Meta.dsimp e ctx
  return e'

private meta def qTrySolveProp (ty : Lean.Expr) (tac : Lean.Elab.Tactic.TacticM Unit) :
    Lean.Elab.Tactic.TacticM (Option Lean.Expr) := do
  let saved ← Lean.saveState
  try
    let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar ty
    let oldGoals ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals [mvar.mvarId!]
    tac
    if (← Lean.Elab.Tactic.getGoals).isEmpty then
      let prf ← Lean.instantiateMVars mvar
      Lean.Elab.Tactic.setGoals oldGoals
      return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

private meta def stepSliceQCore : Lean.Elab.Tactic.TacticM Unit := do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt0 := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else Lean.Meta.whnfR tgt0
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    throwError "ir_step_slice_q: goal is not a `wpOps` judgment"
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops0 := (tgt.getArg! 2).cleanupAnnotations
  let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else Lean.Meta.whnf ops0
  let ops := ops.cleanupAnnotations
  if !ops.isAppOfArity ``List.cons 3 then
    throwError "ir_step_slice_q: empty op list"
  let op0 := (ops.getArg! 1).cleanupAnnotations
  let op ← if op0.isAppOf ``VDec.IR.Op.loadQ || op0.isAppOf ``VDec.IR.Op.loadPairQ then
    pure op0
  else
    Lean.Meta.whnf op0
  let op := op.cleanupAnnotations
  let (width, thmName, addrIdx) ←
    if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
      pure (16, ``wpOps_loadQ_slice_off, op.getArg! 0)
    else if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
      pure (32, ``wpOps_loadPairQ_slice_off, op.getArg! 0)
    else
      throwError "ir_step_slice_q: head op is not loadQ/loadPairQ"
  let rest := ops.getArg! 2
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  let rawAddr := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.as64) (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGet) env addrIdx)
  let targetAddr ← qReduceValProj rawAddr
  let (rootT, offT) ← qSplitConstOff targetAddr
  let atoms := qCollectAtoms P
  for atom in atoms do
    let a0 := atom.cleanupAnnotations
    if a0.isAppOfArity ``AtomSep.ptsTo 3 then
      let base := a0.getArg! 0
      let dq := a0.getArg! 1
      let bs := a0.getArg! 2
      let (rootC, offC) ← qSplitConstOff base
      if ← Lean.Meta.withReducible (Lean.Meta.isDefEq rootT rootC) then
        let diff := (offT - offC).toNat
        if diff < 2 ^ 32 then
          let offExpr := Lean.mkNatLit diff
          let lenExpr ← Lean.Meta.mkAppM ``List.length #[bs]
          let bndTy ← Lean.Meta.mkAppM ``LE.le #[← Lean.Meta.mkAppM ``HAdd.hAdd #[offExpr, Lean.mkNatLit width], lenExpr]
          if let some hbnd ← qTrySolveProp bndTy (Lean.Elab.Tactic.evalTactic (← `(tactic| (
              try simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
                List.length_set, List.length_append, List.length_take, List.length_drop,
                List.length_cons, List.length_nil, List.length_replicate,
                AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
                AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
                BitVec.toNat_ofNat]
              omega)))) then
            let rhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[base, Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) offExpr]
            let eqTy ← Lean.Meta.mkEq rawAddr rhs
            if let some haddr ← qTrySolveProp eqTy (Lean.Elab.Tactic.evalTactic (← `(tactic| (
                first
                  | rfl
                  | (try dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, List.reverse, List.reverseAux, List.append]
                     first | rfl | bv_addr | (simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]; try rfl) | bv_omega))))) then
              let (frameR, eqProof) ← match qPullFirstMatching P (fun e => e == a0) with
                | some (_, some frameR, eqProof) => pure (frameR, eqProof)
                | some (t, none, _) =>
                  let emp := Lean.mkConst ``AtomSep.emp
                  pure (emp, qMkEqSymm qSepPropTy (qMkSepConj t emp) t (Lean.mkApp (Lean.mkConst ``AtomSep.sepConj_emp) t))
                | none => throwError "ir_step_slice_q: failed to pull atom"
              let hent := Lean.mkApp3 (Lean.mkConst ``AtomSep.Entails.of_eq) P (qMkSepConj atom frameR) eqProof
              let partialPrf := Lean.mkAppN (Lean.mkConst thmName)
                #[callees, ab, addrIdx, rest, env, P, frameR, base, dq, bs, offExpr, k, hent, haddr, hbnd]
              let partialTy ← Lean.Meta.whnf (← Lean.Meta.inferType partialPrf)
              let nextMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar partialTy.bindingDomain!
              mvarId.assign (Lean.mkApp partialPrf nextMVar)
              Lean.Elab.Tactic.setGoals [nextMVar.mvarId!]
              return
  throwError "ir_step_slice_q: no in-bounds `ptsTo` slice cell found for {targetAddr} (width {width})"

syntax (name := irStepSliceQTac) "ir_step_slice_q" : tactic

@[tactic irStepSliceQTac]
meta def evalIrStepSliceQ : Lean.Elab.Tactic.Tactic := fun _ => Lean.Elab.Tactic.withMainContext do
  stepSliceQCore

theorem word64_take_drop (bs : List (BitVec 8)) (o n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n (List.drop o bs)) k = word64OfBytesLE bs (o + k) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (List.take n (List.drop o bs)) k,
      ← VDec.IR.word64OfBytesLE_readSlice bs (o + k)]
  congr 1
  simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem word64_take0 (bs : List (BitVec 8)) (n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n bs) k = word64OfBytesLE bs k := by
  simpa using word64_take_drop bs 0 n k h

theorem word64_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word64OfBytesLE (List.drop o bs) k = word64OfBytesLE bs (o + k) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (List.drop o bs) k,
      ← VDec.IR.word64OfBytesLE_readSlice bs (o + k)]
  simp [AtomSep.Pure.readSlice, List.drop_drop]

theorem word128_take_drop_k (bs : List (BitVec 8)) (o n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n (List.drop o bs)) k = word128OfBytesLE bs (o + k) := by
  have hlo : word64OfBytesLE (List.take n (List.drop o bs)) k = word64OfBytesLE bs (o + k) :=
    word64_take_drop bs o n k (by omega)
  have hhi : word64OfBytesLE (List.take n (List.drop o bs)) (k + 8) = word64OfBytesLE bs (o + k + 8) := by
    rw [word64_take_drop bs o n (k + 8) (by omega), Nat.add_assoc]
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take_k (bs : List (BitVec 8)) (n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n bs) k = word128OfBytesLE bs k := by
  simpa using word128_take_drop_k bs 0 n k h

theorem word128_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word128OfBytesLE (List.drop o bs) k = word128OfBytesLE bs (o + k) := by
  have hlo : word64OfBytesLE (List.drop o bs) k = word64OfBytesLE bs (o + k) := word64_drop_k bs o k
  have hhi : word64OfBytesLE (List.drop o bs) (k + 8) = word64OfBytesLE bs (o + k + 8) := by
    rw [word64_drop_k bs o (k + 8), Nat.add_assoc]
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.take 16 (List.take 32 (List.drop o bs))) 0 = word128OfBytesLE bs o := by
  rw [List.take_take]; simpa using word128_take_drop_k bs o 16 0 (by omega)

theorem word128_drop16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.drop 16 (List.take 32 (List.drop o bs))) 0 = word128OfBytesLE bs (o + 16) := by
  rw [List.drop_take, List.drop_drop]; simpa using word128_take_drop_k bs (o + 16) 16 0 (by omega)

theorem word128_take16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.take 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 0 := by
  simpa using word128_take16_take32_drop bs 0

theorem word128_drop16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.drop 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 16 := by
  simpa using word128_drop16_take32_drop bs 0

/-- Normalize `ir_step_mem` slice-load expressions into `word{64,128}OfBytesLE bs off`. -/
macro "norm_slice_words" : tactic =>
  `(tactic| (
    try simp (discharger := omega) only [
      word128_take16_take32_drop, word128_drop16_take32_drop,
      word128_take16_take32, word128_drop16_take32,
      word128_take_drop_k, word128_take_k, word128_drop_k,
      word64_take_drop, word64_take0, word64_drop_k,
      Nat.add_zero, Nat.reduceAdd]))

/-- Step pure ops, scalar/vector memory ops, and arbitrary-offset slice loads (including `loadQ`/`loadPairQ`). -/
macro "ir_steps_all" : tactic =>
  `(tactic| (
    try dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append]
    try ir_unfold_block_proj
    repeat (first | ir_step_mem | ir_step_slice | ir_step_slice_q)
    try (
      (first
        | apply VDec.IR.wpOps_nil_jump_intro
        | apply VDec.IR.wpOps_nil_condBr_intro
        | apply VDec.IR.wpOps_nil_ret_intro
        | apply VDec.IR.wpOps_nil_switch_intro
        | apply VDec.IR.wpOps.nil)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])
    norm_slice_words))

/-! ## 2. Shared VDec Lifting, Epilogue `blk 163 → 166`, and Error Join `blk 104 → 166` -/

theorem statesRecv_lift_spec {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab →
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  statesRecv_lift_abi deps contracts spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
    hctx spqrStatesRecv_decompiled spqrStatesRecv_all64 rfl (by decide) (by decide)
    rfl rfl (by decide)
    (fun _ r hr hk ht => spqrStatesRecv_noVen pl hpl.ven_states_recv r hr hk ht)
    (by decide)
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    abiSpec hstack hpre_args hpost_indep hok

set_option maxHeartbeats 1200000 in
theorem epilogue_163_raw_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpost :
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗
        frame)
      (tailPost := tailPost) := by
  have ⟨hab_nn, _, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_sep_rw [ptsToUninit_split2 (outPtr + 512#64) 376 72 (by decide)]
  have h1 : (outPtr + 512#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := outPtr) (n1 := 512) (n2 := 376) (by omega)
  have h2 : (ab 0 + 496#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega)
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full b496)) with rvMc
  rotate_left 1
  · exact ⟨.full, b496, rfl⟩
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 3168]
  have hpost' :
      (EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
        p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
        p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
        w400 w408 w416 w424 w480 b432 b448 b496 b880 ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post [] := by
    rw [epilogueOut_to_raw outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 h432 h448 h496 h880, sepConj_assoc]
    exact hpost
  refine VDec.IR.IRReaches.bupd (AtomSep.Entails.trans ?_ hpost') ?_
  · simp only [EpilogueOut, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd,
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b880.length),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b432.length),
      List.drop_zero, List.take_of_length_le (by omega : b880.length ≤ 16),
      List.take_of_length_le (by omega : b432.length ≤ 16)]
    sep_cancel
  · ir_enter; ir_ret

/-- Shared error-return join block `blk 104 → blk 166` (used by Arms 4, 5, 9 on `.error (.err err)`). -/
theorem blk104_err_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr w0 w1 w2 : BitVec 64) (err : Error)
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (Rerr : SepProp)
    (hpackErr : (ptsToU64 (outPtr + 8#64) .full w0 ∗ ptsToU64 (outPtr + 16#64) .full w1 ∗
      ptsToU64 (outPtr + 24#64) .full w2 ∗ Rerr) ⊢ SpqrErrorOwn (outPtr + 8#64) .full err)
    (hpost :
      (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 104
      [.i64 outPtr, .i64 w2, .i64 w0]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 424 ∗ ptsToU64 (ab 0 + 424#64) .full w1 ∗ ptsToUninit (ab 0 + 432#64) 3632 ∗
        Rerr ∗ frame)
      (tailPost := tailPost) := by
  ir_enter
  ir_alloca_split outPtr [8, 8, 8, 8, 928]
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  refine VDec.IR.IRReaches.bupd (Entails.trans ?_ hpost) ?_
  · dsimp only [StatesRecvResultOwn]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail928))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hbndOut, htail928⟩ Entails.rfl))
    have hv : vecNoneNicheWord = 0xffffffffffffffff#64 := rfl
    rw [hv]
    sep_rw [hpackErr]
    sep_cancel
  · ir_enter; ir_ret

/-! ## 3. Cap-Bound & Niche-Word Openers + Pure Flag Helpers -/

theorem addPState_eq_false_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .EQ (AtomSep.addPState w k) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, beq_eq_false_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

theorem addPState_ne_true_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .NE (AtomSep.addPState w k) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at h1
  omega

/-- Open `SpqrErrorOwn` (`24` B) into 3 `u64` words + frame `Rerr` with a relocatable re-packer. -/
theorem open_spqrErrorOwn (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ (w0 w1 w2 : BitVec 64) (Rerr : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
            ptsToU64 (dst + 16#64) .full w2 ∗ Rerr ⊢ SpqrErrorOwn dst .full err)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsToU64 (ptr + 16#64) .full w2 ∗ Rerr := by
  dsimp only [SpqrErrorOwn]
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨hbnd, hmatch⟩ => ?_
  have hlen : bs.length = 24 := hmatch.1
  have hbs : bs = leBytes64 (word64OfBytesLE bs 0) ++
      (leBytes64 (word64OfBytesLE bs 8) ++ leBytes64 (word64OfBytesLE bs 16)) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)]
    simp only [AtomSep.Pure.readSlice]
    rw [slice_append_contig bs (by omega) (by omega), slice_append_contig bs (by omega) (by omega)]
    simpa using (List.take_of_length_le (by omega : bs.length ≤ 24)).symm
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
    intro p
    conv_lhs => rw [hbs]
    rw [ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  rw [hsplit_any ptr]
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 8))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 16))
  cases err with
  | invalidParams msg =>
    dsimp only at hmatch ⊢
    refine Entails.trans ?_ (sepExists_intro _ (∃ₛ sPtr : BitVec 64,
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length) ∧
        sPtr.toNat + (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat)))
    refine pure_sepConj_intro_left ?_ (by rw [sepConj_assoc, sepConj_assoc]; exact Entails.rfl)
    intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hdst, hmatch⟩ ?_
    rw [hsplit_any dst, sepConj_assoc, sepConj_assoc]; exact Entails.rfl
  | _ =>
    dsimp only at hmatch ⊢
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ?_ (by rw [sepConj_assoc, sepConj_assoc]; exact Entails.rfl)
    intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hdst, hmatch⟩ ?_
    rw [hsplit_any dst, sepConj_assoc, sepConj_assoc]; exact Entails.rfl

/-- Open `AuthenticatorOwn` (`48` B) exposing `(word64OfBytesLE bs 0).toNat < 2 ^ 63`. -/
theorem open_authenticator_cap_lt (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (ptr : BitVec 64) :
    AuthenticatorOwn block ptr .full auth ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ AuthenticatorOwn block dst .full auth)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [AuthenticatorOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen_root : SpqrByteVecOwn block ptr .full auth.rootKey ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (Hroot : SepProp),
        ⌜cap < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
              ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot ⊢
              SpqrByteVecOwn block dst .full auth.rootKey)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot := by
    dsimp only [SpqrByteVecOwn]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
    refine pure_sepConj_elim_left fun ⟨_, hle, hcap, hbuf_nn, hbuf_bnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (if cap = 0 then emp
      else ptsTo bufPtr .full auth.rootKey ∗
        (if Dfrac.full = Dfrac.full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 auth.rootKey.length) (cap - auth.rootKey.length) ∗
          block bufPtr cap
        else emp)))
    refine pure_sepConj_intro_left ⟨hcap, ?_⟩ Entails.rfl
    intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hle, hcap, hbuf_nn, hbuf_bnd⟩ Entails.rfl
  have hopen24 := relocatable_spqrByteVecOwn block auth.macKey (ptr + 24#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega))
  dsimp only at hopen24
  refine Entails.trans (sepConj_mono_left _ hopen_root) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hroot => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hcap, hrec_root⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (ptr + 24#64) .full auth.macKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H24 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  let bs48 := leBytes64 (BitVec.ofNat 64 cap) ++
    (leBytes64 bufPtr ++ (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ bs24))
  refine Entails.trans ?_ (sepExists_intro _ bs48)
  refine Entails.trans ?_ (sepExists_intro _ (Hroot ∗ H24))
  have hlen48 : bs48.length = 48 := by simp [bs48, hbs24]
  have hw0 : word64OfBytesLE bs48 0 = BitVec.ofNat 64 cap := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htake : AtomSep.Pure.readSlice bs48 0 8 = leBytes64 (BitVec.ofNat 64 cap) := by
      dsimp only [bs48, AtomSep.Pure.readSlice]
      exact List.take_left' (by simp)
    rw [htake]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hcap_lt : (word64OfBytesLE bs48 0).toNat < 2 ^ 63 := by
    rw [hw0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hcap
  refine pure_sepConj_intro_left ⟨hlen48, hcap_lt, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bs48]
    rw [ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hdst ?_
    have hr1 := hrec_root dst (by omega)
    have hr2 := hrec24 (dst + 24#64) (add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 24) (by omega))
    change _ ⊢ SpqrByteVecOwn block dst .full auth.rootKey ∗
      SpqrByteVecOwn block (dst + 24#64) .full auth.macKey
    sep_rw [hr1, hr2]
    sep_perm
  · dsimp only [bs48]
    rw [ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      ptsTo (ptr + 24#64) .full bs24) ∗ _
    sep_perm

/-- Open `ChunkedEkSentCt1ReceivedOwn` (`504` B) exposing first-word `< 2^63` and `epoch` at `+96`. -/
theorem open_chunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    ChunkedEkSentCt1ReceivedOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 504 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 96 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  have hrel48 := Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.dk)
    (relocatable_spqrByteVecOwn block s.uc.ct1)
  have hopen48 := hrel48 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 48) (by omega))
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ct2 (ptr + 0x68#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x68) (n2 := 400) (by omega))
  dsimp only at hopen48 hopen_dec
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen48
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full s.uc.auth ∗
    (SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.dk ∗
     SpqrByteVecOwn block (ptr + 0x48#64) .full s.uc.ct1) ∗
    PolyDecoderOwn block (ptr + 0x68#64) .full s.receiving_ct2 ∗
    ptsToU64 (ptr + 0x60#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block s.uc.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.dk ∗
     SpqrByteVecOwn block (ptr + 0x48#64) .full s.uc.ct1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen48) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48b => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hb => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48b, hrecb⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x68#64) .full s.receiving_ct2 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (bs48b ++ (leBytes64 s.uc.epoch ++ bs400))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ Hb ∗ Hd))
  have hlen : bsAll.length = 504 := by simp [bsAll, hbs48, hbs48b, hbs400]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0,
        ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  have hw96 : word64OfBytesLE bsAll 96 = s.uc.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 96]
    have htk : AtomSep.Pure.readSlice bsAll 96 8 = leBytes64 s.uc.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 96 - bs48.length = 48 by omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 48 - bs48b.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw96, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs48b, hbs400]),
        ptsTo_append (by simp [hbs48b, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h48b : BitVec.ofNat 64 bs48b.length = 0x30#64 := by rw [hbs48b]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h48b, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
    have hra := hreca dst (by omega)
    have hrb := hrecb (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 48) (by omega))
    have hrd := hrecd (dst + 0x68#64) (add_ofNat_bound (ptr := dst) (n1 := 0x68) (n2 := 400) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrb
    change _ ⊢ (AuthenticatorOwn block dst .full s.uc.auth ∗
      SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.dk ∗
      SpqrByteVecOwn block (dst + 0x48#64) .full s.uc.ct1 ∗
      ptsTo (dst + 0x60#64) .full (leBytes64 s.uc.epoch)) ∗
      PolyDecoderOwn block (dst + 0x68#64) .full s.receiving_ct2
    sep_rw [hra, hrb, hrd]
    sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs48b, hbs400]),
        ptsTo_append (by simp [hbs48b, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h48b : BitVec.ofNat 64 bs48b.length = 0x30#64 := by rw [hbs48b]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h48b, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsTo (ptr + 0x30#64) .full bs48b ∗
      ptsToU64 (ptr + 0x60#64) .full s.uc.epoch ∗ ptsTo (ptr + 0x68#64) .full bs400) ∗ Ha ∗ Hb ∗ Hd
    sep_perm

/-- Open `UnchunkedNoHeaderReceivedOwn ∗ PolyDecoderOwn` (`456` B) exposing first-word `< 2^63` and `epoch` at `+48`. -/
theorem open_noHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedNoHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 456 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 48 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedNoHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [UnchunkedNoHeaderReceivedOwn]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbnd56 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full s.uc.auth ∗
    PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr ∗
    ptsToU64 (ptr + 0x30#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block s.uc.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr ∗ _) ?_
  have hdec_bnd : PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr ⊢
      ⌜(ptr + 0x38#64).toNat + 400 ≤ 2 ^ 64⌝ ∗ PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr := by
    dsimp only [PolyDecoderOwn]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun h => ?_
    refine pure_sepConj_intro_left h.1 (Entails.trans ?_ (sepExists_intro _ pad))
    exact pure_sepConj_intro_left h Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdec_bnd) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hdbnd => ?_
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_hdr (ptr + 0x38#64) hdbnd
  dsimp only at hopen_dec
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (leBytes64 s.uc.epoch ++ bs400)
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ Hd))
  have hlen : bsAll.length = 456 := by simp [bsAll, hbs48, hbs400]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0,
        ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  have hw48 : word64OfBytesLE bsAll 48 = s.uc.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 48]
    have htk : AtomSep.Pure.readSlice bsAll 48 8 = leBytes64 s.uc.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 48 - bs48.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw48, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs400]), ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
    have hra := hreca dst (by omega)
    have hrd := hrecd (dst + 0x38#64) (add_ofNat_bound (ptr := dst) (n1 := 0x38) (n2 := 400) (by omega))
    change _ ⊢ (AuthenticatorOwn block dst .full s.uc.auth ∗
      ptsTo (dst + 0x30#64) .full (leBytes64 s.uc.epoch)) ∗
      PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr
    sep_rw [hra, hrd]
    sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs400]), ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsToU64 (ptr + 0x30#64) .full s.uc.epoch ∗
      ptsTo (ptr + 0x38#64) .full bs400) ∗ Ha ∗ Hd
    sep_perm

/-- Open `UnchunkedHeaderReceivedOwn ∗ PolyDecoderOwn` (`480` B) exposing first-word `< 2^63`. -/
theorem open_headerReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 480 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [UnchunkedHeaderReceivedOwn]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbnd80 => ?_
  have hopen_hdr := relocatable_spqrByteVecOwn block s.uc.hdr (ptr + 0x30#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 24) (by omega))
  dsimp only at hopen_hdr
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full s.uc.auth ∗
    SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.hdr ∗
    PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek ∗
    ptsToU64 (ptr + 0x48#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block s.uc.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.hdr ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_hdr) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hh => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs24, hrech⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek ∗ _) ?_
  have hdec_bnd : PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek ⊢
      ⌜(ptr + 0x50#64).toNat + 400 ≤ 2 ^ 64⌝ ∗ PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek := by
    dsimp only [PolyDecoderOwn]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun h => ?_
    refine pure_sepConj_intro_left h.1 (Entails.trans ?_ (sepExists_intro _ pad))
    exact pure_sepConj_intro_left h Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdec_bnd) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hdbnd => ?_
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ek (ptr + 0x50#64) hdbnd
  dsimp only at hopen_dec
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (bs24 ++ (leBytes64 s.uc.epoch ++ bs400))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ Hh ∗ Hd))
  have hlen : bsAll.length = 480 := by simp [bsAll, hbs48, hbs24, hbs400]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0,
        ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs24, hbs400]),
        ptsTo_append (by simp [hbs24, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h24 : BitVec.ofNat 64 bs24.length = 0x18#64 := by rw [hbs24]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h24, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
    have hra := hreca dst (by omega)
    have hrh := hrech (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 24) (by omega))
    have hrd := hrecd (dst + 0x50#64) (add_ofNat_bound (ptr := dst) (n1 := 0x50) (n2 := 400) (by omega))
    change _ ⊢ (AuthenticatorOwn block dst .full s.uc.auth ∗
      SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
      ptsTo (dst + 0x48#64) .full (leBytes64 s.uc.epoch)) ∗
      PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek
    sep_rw [hra, hrh, hrd]
    sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs24, hbs400]),
        ptsTo_append (by simp [hbs24, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h24 : BitVec.ofNat 64 bs24.length = 0x18#64 := by rw [hbs24]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h24, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsTo (ptr + 0x30#64) .full bs24 ∗
      ptsToU64 (ptr + 0x48#64) .full s.uc.epoch ∗ ptsTo (ptr + 0x50#64) .full bs400) ∗ Ha ∗ Hh ∗ Hd
    sep_perm

/-- Open `UnchunkedCt1SentOwn ∗ PolyDecoderOwn` (`528` B) exposing first-word `< 2^63` and `epoch` at `+120`. -/
theorem open_ct1AcknowledgedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedCt1SentOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 528 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedCt1SentOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [UnchunkedCt1SentOwn]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbnd128 => ?_
  have hrel72 := Relocatable.seq
    (Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.hdr) (relocatable_spqrByteVecOwn block s.uc.es))
    (relocatable_spqrByteVecOwn block s.uc.ct1)
  have hopen72 := hrel72 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 72) (by omega))
  dsimp only at hopen72
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen72
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full s.uc.auth ∗
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.hdr ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full s.uc.es) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full s.uc.ct1) ∗
    PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek ∗
    ptsToU64 (ptr + 0x78#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block s.uc.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full s.uc.hdr ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full s.uc.es) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full s.uc.ct1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek ∗ _) ?_
  have hdec_bnd : PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek ⊢
      ⌜(ptr + 0x80#64).toNat + 400 ≤ 2 ^ 64⌝ ∗ PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek := by
    dsimp only [PolyDecoderOwn]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun h => ?_
    refine pure_sepConj_intro_left h.1 (Entails.trans ?_ (sepExists_intro _ pad))
    exact pure_sepConj_intro_left h Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hdec_bnd) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hdbnd => ?_
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ek (ptr + 0x80#64) hdbnd
  dsimp only at hopen_dec
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (bs72 ++ (leBytes64 s.uc.epoch ++ bs400))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ H72 ∗ Hd))
  have hlen : bsAll.length = 528 := by simp [bsAll, hbs48, hbs72, hbs400]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0,
        ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  have hw120 : word64OfBytesLE bsAll 120 = s.uc.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 120]
    have htk : AtomSep.Pure.readSlice bsAll 120 8 = leBytes64 s.uc.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 120 - bs48.length = 72 by omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 72 - bs72.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw120, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72, hbs400]),
        ptsTo_append (by simp [hbs72, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h72, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
    have hra := hreca dst (by omega)
    have hr72 := hrec72 (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 72) (by omega))
    have hrd := hrecd (dst + 0x80#64) (add_ofNat_bound (ptr := dst) (n1 := 0x80) (n2 := 400) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr72
    change _ ⊢ (AuthenticatorOwn block dst .full s.uc.auth ∗
      SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
      SpqrByteVecOwn block (dst + 0x48#64) .full s.uc.es ∗
      SpqrByteVecOwn block (dst + 0x60#64) .full s.uc.ct1 ∗
      ptsTo (dst + 0x78#64) .full (leBytes64 s.uc.epoch)) ∗
      PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek
    sep_rw [hra, hr72, hrd]
    sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72, hbs400]),
        ptsTo_append (by simp [hbs72, hbs400]),
        ptsTo_append (by simp [hbs400])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h48, h72, h8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsTo (ptr + 0x30#64) .full bs72 ∗
      ptsToU64 (ptr + 0x78#64) .full s.uc.epoch ∗ ptsTo (ptr + 0x80#64) .full bs400) ∗ Ha ∗ H72 ∗ Hd
    sep_perm

/-- Open `EpochSecretOwn` (`32` B) into `bs32` + `Hsec` with a relocatable re-packer to `OptEpochSecretOwn (some es)`. -/
theorem open_epochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (es : EpochSecret) (ptr : BitVec 64) :
    EpochSecretOwn block ptr .full es ⊢
      ∃ₛ (bs32 : List (BitVec 8)) (Hsec : SepProp),
        ⌜bs32.length = 32 ∧
          ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
            (ptsTo dst .full bs32 ∗ Hsec ⊢ OptEpochSecretOwn block dst .full (some es))⌝ ∗
        ptsTo ptr .full bs32 ∗ Hsec := by
  dsimp only [EpochSecretOwn, OptEpochSecretOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen24 := relocatable_spqrByteVecOwn block es.secret ptr (by omega)
  dsimp only at hopen24
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hsec => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ (bs24 ++ leBytes64 es.epoch))
  refine Entails.trans ?_ (sepExists_intro _ Hsec)
  refine pure_sepConj_intro_left ⟨by simp [hbs24], ?_⟩ ?_
  · intro dst hdst
    rw [ptsTo_append (by simp [hbs24])]
    have h24 : BitVec.ofNat 64 bs24.length = 0x18#64 := by rw [hbs24]
    rw [h24]
    refine pure_sepConj_intro_left hdst ?_
    have hr := hrec24 dst (by omega)
    change _ ⊢ SpqrByteVecOwn block dst .full es.secret ∗ ptsTo (dst + 0x18#64) .full (leBytes64 es.epoch)
    sep_rw [hr]
    sep_perm
  · rw [ptsTo_append (by simp [hbs24])]
    have h24 : BitVec.ofNat 64 bs24.length = 0x18#64 := by rw [hbs24]
    rw [h24]
    change _ ⊢ (ptsTo ptr .full bs24 ∗ ptsToU64 (ptr + 0x18#64) .full es.epoch) ∗ Hsec
    sep_perm

/-- Open `MessageOwn` when `msg.payload` is not a specific payload tag `badTag`. -/
theorem messageOwn_open_tag_ne (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (P : BitVec 8 → Prop)
    (hP : match msg.payload with
      | .none => P 0#8
      | .hdr _ => P 1#8
      | .ek _ => P 2#8
      | .ekCt1Ack _ => P 3#8
      | .ct1Ack _ => P 4#8
      | .ct1 _ => P 5#8
      | .ct2 _ => P 6#8) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (R : SepProp),
        ⌜P tag ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
          MessageOwn msgPtr dqMsg msg)⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R := by
  dsimp only [MessageOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  cases hpay : msg.payload with
  | none =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad : List (BitVec 8),
        ⌜pad.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpad => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg pad))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hpad Entails.rfl))
    sep_perm
  | ct1Ack b =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad : List (BitVec 8),
        ⌜pad.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpad => ?_
    refine Entails.trans ?_ (sepExists_intro _ 4#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg pad))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hpad Entails.rfl))
    sep_perm
  | hdr c =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ 1#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    sep_perm
  | ek c =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ 2#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    sep_perm
  | ekCt1Ack c =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ 3#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    sep_perm
  | ct1 c =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ 5#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    sep_perm
  | ct2 c =>
    rw [hpay] at hP; dsimp only at hP ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ 6#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨hP, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    sep_perm

/-! ## 4. Offset-Parameterized `epilogueStateBytes` Slice Collapses (`464`, `488`, `512`, `536`) -/

theorem leBytes128_word128OfBytesLE_eq_readSlice (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = List.take 16 (List.drop off bs) :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) h

theorem leBytes64_word64OfBytesLE_eq_take_drop (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = List.take 8 (List.drop off bs) :=
  AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h

/-- `epilogueStateBytes.take 464 = leBytes64 tag ++ bs.take 456 (bs.drop off0)`. -/
theorem epilogueStateBytes_take464_off
    (tag p1 p34 p35 w400 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 456 ≤ bs.length) :
    (epilogueStateBytes p1
      (word64OfBytesLE bs (off0 + 16)) tag
      (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
      (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
      (word64OfBytesLE bs (off0 + 120)) p34 p35
      (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
      (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
      (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
      (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
      (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
      (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
      (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
      (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
      (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
      (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
      (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
      (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
      w400 (word64OfBytesLE bs (off0 + 72)) (word64OfBytesLE bs (off0 + 448))
      (word64OfBytesLE bs (off0 + 8)) w480 b448 b496 b880).take 464 =
    leBytes64 tag ++ List.take 456 (List.drop off0 bs) := by
  unfold epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 456 = 464)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  simp only [Nat.add_zero]
  exact List.take_left' (by simp; omega)

/-- `epilogueStateBytes.take 488 = leBytes64 tag ++ bs.take 480 (bs.drop off0)`. -/
theorem epilogueStateBytes_take488_off
    (tag p1 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 480 ≤ bs.length) :
    (epilogueStateBytes p1
      (word64OfBytesLE bs (off0 + 16)) tag
      (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
      (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
      (word64OfBytesLE bs (off0 + 120))
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
      (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
      (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
      (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
      (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
      (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
      (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
      (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
      (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
      (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
      (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
      (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 72))
      (word64OfBytesLE bs (off0 + 448)) (word64OfBytesLE bs (off0 + 8))
      w480 b448 b496 b880).take 488 =
    leBytes64 tag ++ List.take 480 (List.drop off0 bs) := by
  unfold epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 480 = 488)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  simp only [Nat.add_zero]
  exact List.take_left' (by simp; omega)

/-- `epilogueStateBytes.take 512 = leBytes64 tag ++ bs.take 504 (bs.drop off0)`. -/
theorem epilogueStateBytes_take512_off
    (tag w480 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 504 ≤ bs.length) :
    (epilogueStateBytes (word64OfBytesLE bs (off0 + 496))
      (word64OfBytesLE bs (off0 + 16)) tag
      (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
      (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
      (word64OfBytesLE bs (off0 + 120))
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
      (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
      (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
      (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
      (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
      (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
      (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
      (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
      (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
      (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
      (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
      (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 72))
      (word64OfBytesLE bs (off0 + 448)) (word64OfBytesLE bs (off0 + 8))
      w480 b448 b496 (leBytes128 (word128OfBytesLE bs (off0 + 480)))).take 512 =
    leBytes64 tag ++ List.take 504 (List.drop off0 bs) := by
  unfold epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 504 = 512)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  simp only [Nat.add_zero]
  exact List.take_left' (by simp; omega)

/-- `epilogueStateBytes.take 536 = leBytes64 tag ++ bs.take 528 (bs.drop off0)` when `b496` starts with
`leBytes128 (word128OfBytesLE bs (off0 + 504)) ++ leBytes64 (word64OfBytesLE bs (off0 + 520))`. -/
theorem epilogueStateBytes_take536_off
    (tag w480 : BitVec 64) (bs b448 rem352 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 528 ≤ bs.length) :
    (epilogueStateBytes (word64OfBytesLE bs (off0 + 496))
      (word64OfBytesLE bs (off0 + 16)) tag
      (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
      (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
      (word64OfBytesLE bs (off0 + 120))
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
      (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
      (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
      (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
      (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
      (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
      (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
      (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
      (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
      (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
      (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
      (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 72))
      (word64OfBytesLE bs (off0 + 448)) (word64OfBytesLE bs (off0 + 8))
      w480 b448
      (leBytes128 (word128OfBytesLE bs (off0 + 504)) ++
        (leBytes64 (word64OfBytesLE bs (off0 + 520)) ++ rem352))
      (leBytes128 (word128OfBytesLE bs (off0 + 480)))).take 536 =
    leBytes64 tag ++ List.take 528 (List.drop off0 bs) := by
  unfold epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs, List.append_assoc]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 528 = 536)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  simp only [Nat.add_zero]
  exact List.take_left' (by simp; omega)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
