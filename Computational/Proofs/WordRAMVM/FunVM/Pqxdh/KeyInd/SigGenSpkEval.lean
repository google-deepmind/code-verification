/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

/-!
# FunVM KeyInd `Sig` `GenSPK` Handler Evaluation

Symbolic evaluation (`EvalOk`) and invariant preservation (`SigVMStructInv` / `SigVMInv`
with `mOn → mOn + 1`) for `sigHandleGenSPKFn` (`.genSPK u j`), covering both the target-principal
signing-oracle branch (`idSigSign`, decrementing `signBudget`) and the non-target primitive signing
branch (`idPrimSigSign`) via a shared `eval_genSpkTail` helper.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval

public section

open _root_.SignalPqxdh (Bytes KeyIndResponse PreKeyBundleInput PrimQuery PrincipalEntry
  QueryBudget Setup SigQuery DdhQuery SpkBundleEntry encodeEC encodeKEM primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (optNatMatches)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal
  OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idEncodeEC idEncodeKEM
  idPrimSigSign idPrimX25519Base idSampleKemKeyGen optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle
  SigCostBounded shortAns_sigDdh_sig_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindSpkByKey
  keyIndRespToFVal mkRespNone preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  prinEntryToFVal shortAns_sigSign_len shortAns_x25519Base_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  eval_findPrinByIdFn eval_findSpkByKeyFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitBulk
  primUnitHeap primUnitStep sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigFindPrinById idSigSign
  sigFProg sigHandleGenSPKFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv SigVMState
  SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel le_maxB_of_le_2pow14
  le_maxB_of_le_32 le_maxB_of_le_64 linLe_sound ls lv nat_le_ble sigFProg_get_findPrinById
  sigFProg_get_findSpkByKey sigVMStateToFVal uint32_ofNat_toNat_of_lt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_bulk_eq
  fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (EmitShortSig evalOk_seq_k)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_encodeEC_sig
  eval_call_encodeKEM_sig eval_call_primSigSign_sig eval_call_sampleKemKeyGen_sig
  eval_call_sigSign_sig eval_call_x25519Base_sig primUnitHeap_mono primUnitStep_mono)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
  (not_mem_map_fst_of_find?_none)

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-! ## Spec & Invariant Preservation -/

@[expose] def sigHandleGenSPKSpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (vs : SigVMState S) (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
  if (vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val))).isSome then
    return (vs, .noneResp)
  let some (_, uEntry) := vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val)
    | return (vs, .noneResp)
  if optNatMatches vs.st.resolvedPrin? u.val then
    match vs.st.inner.signBudget with
    | 0 => return (vs, .noneResp)
    | signBudget' + 1 =>
      let spkSk ← sampleBytes 32
      let spkPk ← emitPrim (.x25519Base spkSk)
      let spkSig ← emitSig (.sign (encodeEC spkPk))
      let (pqspkPk, pqspkSk) ← sampleKemKeyGenSpec emitPrim
      let pqspkSig ← emitSig (.sign (encodeKEM pqspkPk))
      let bEntry : SpkBundleEntry := {
        spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
        pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
      let base' := { vs.st.inner.fg.base with
        spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles }
      let bundleOut : PreKeyBundleInput := {
        ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
        opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
      let vs' : SigVMState S := { vs with
        st := { vs.st with inner := { vs.st.inner with
          fg := { vs.st.inner.fg with base := base' }, signBudget := signBudget' } } }
      return (vs', .bundleResp bundleOut)
  else
    let spkSk ← sampleBytes 32
    let spkPk ← emitPrim (.x25519Base spkSk)
    let r1 ← sampleBytes 64
    let spkSig ← emitPrim (.sigSign uEntry.secIKAsign (encodeEC spkPk) r1)
    let (pqspkPk, pqspkSk) ← sampleKemKeyGenSpec emitPrim
    let r2 ← sampleBytes 64
    let pqspkSig ← emitPrim (.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) r2)
    let bEntry : SpkBundleEntry := {
      spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
      pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
    let base' := { vs.st.inner.fg.base with
      spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles }
    let bundleOut : PreKeyBundleInput := {
      ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
      opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with
        fg := { vs.st.inner.fg with base := base' } } } }
    return (vs', .bundleResp bundleOut)

private theorem sigGenSpk_struct_cons {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (hNone : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) = none)
    (bEntry : SpkBundleEntry) (sb' : Nat) :
    let base' := { vs.st.inner.fg.base with
      spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with
        fg := { vs.st.inner.fg with base := base' }, signBudget := sb' } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    spk_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.spk_nodup⟩
    spk_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt⟩) (hSt.spk_lt e)
    spk_len_on := Nat.succ_le_succ hSt.spk_len_on }

private def genSpkTailStmt : FStmt := seqList [
  .mkTuple 20 [1, 2, 11, 12, 17, 16], .mkCons 3 20 3, .setField 0 0 2 3,
  .constUnit 20, .mkTag 20 0 20, .getField 21 9 2,
  .mkTuple 18 [16, 19], .mkTuple 18 [2, 18], .mkTuple 18 [20, 18],
  .mkTuple 18 [14, 18], .mkTuple 18 [12, 18], .mkTuple 18 [2, 18],
  .mkTuple 18 [21, 18], .mkTag 18 4 18, .mkTuple 0 [0, 18] ]

private def genSpkTargetWorkStmt : FStmt :=
  .seq (.natOp 10 .sub 10 6) (.seq (.setField 0 0 18 10)
    (.seq (.randBytes 11 32) (.seq (.call 12 (cryptoBaseId + idPrimX25519Base) [11])
      (.seq (.call 13 (cryptoBaseId + idEncodeEC) [12]) (.seq (.call 14 idSigSign [13])
        (.seq (.call 15 (cryptoBaseId + idSampleKemKeyGen) [])
          (.seq (.getField 16 15 0) (.seq (.getField 17 15 1)
            (.seq (.call 18 (cryptoBaseId + idEncodeKEM) [16])
              (.seq (.call 19 idSigSign [18]) genSpkTailStmt))))))))))

private def genSpkOtherStmt : FStmt :=
  .seq (.getField 10 9 1)
    (.seq (.randBytes 11 32) (.seq (.call 12 (cryptoBaseId + idPrimX25519Base) [11])
      (.seq (.randBytes 13 64) (.seq (.call 14 (cryptoBaseId + idEncodeEC) [12])
        (.seq (.call 14 (cryptoBaseId + idPrimSigSign) [10, 14, 13])
          (.seq (.call 15 (cryptoBaseId + idSampleKemKeyGen) [])
            (.seq (.getField 16 15 0) (.seq (.getField 17 15 1)
              (.seq (.randBytes 18 64) (.seq (.call 19 (cryptoBaseId + idEncodeKEM) [16])
                (.seq (.call 19 (cryptoBaseId + idPrimSigSign) [10, 19, 18]) genSpkTailStmt)))))))))))

private theorem eval_genSpkTargetWork {S : Setup} (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (hSig : SigCostBounded qCostSig cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat} (hFuelKem : 1 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (uid : Nat) (uEntry : PrincipalEntry) (sb' : Nat)
    (hFindS : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) = none)
    (hMemP : (uid, uEntry) ∈ vs.st.inner.fg.base.principals)
    (hBud : vs.st.inner.signBudget = sb' + 1) {e8 : FEnv}
    (hA8 : EnvAgrees e8 [(0, sigVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
      (3, .list (vs.st.inner.fg.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
      (6, .nat 1), (9, prinEntryToFVal uid uEntry), (10, .nat (sb' + 1))]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) genSpkTargetWorkStmt e8
      (do let spkSk ← sampleBytes 32
          let spkPk ← emitPrim (.x25519Base spkSk)
          let spkSig ← emitSig (.sign (encodeEC spkPk))
          let (pqspkPk, pqspkSk) ← sampleKemKeyGenSpec emitPrim
          let pqspkSig ← emitSig (.sign (encodeKEM pqspkPk))
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let base' := { vs.st.inner.fg.base with
            spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles }
          let bundleOut : PreKeyBundleInput := {
            ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
            opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
          let vs' : SigVMState S := { vs with
            st := { vs.st with inner := { vs.st.inner with
              fg := { vs.st.inner.fg with base := base' }, signBudget := sb' } } }
          return (vs', .bundleResp bundleOut))
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 4 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 4 * primUnitStep (cS + 2) maxB + 160 ∧
          c.bulk ≤ 4 * primUnitBulk cB maxB + maxB + 64 ∧
          c.heap ≤ 4 * primUnitHeap (cH + 3) maxB + maxB + 220)) := by
  dsimp only [genSpkTargetWorkStmt]
  refine evalOk_peel (n := 2) hA8 rfl fun e9 hA9 => ?_
  refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
      bs.length = 32 ∧ e = Function.update e9 11 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
      (fun _ h => ⟨h, rfl, rfl⟩)) fun spkSk e10 c10 ⟨hSkLen, he10, hc10⟩ => ?_
  subst he10 hc10; have hA10 := hA9.update 11 (.bytes spkSk)
  refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 12 11 _ spkSk (hA10.get 11 rfl))
    fun spkPk e11 c11 ⟨he11, hSpkPkMem, hc11q, hc11Cost⟩ => ?_
  subst he11; have hA11 := hA10.update 12 (.bytes spkPk)
  refine evalOk_seq_pureStmt (eval_call_encodeEC_sig (oracleSem := oracleSem) tO S b 13 12 _ spkPk (hA11.get 12 rfl)) ?_
  have hA12 := hA11.update 13 (.bytes (encodeEC spkPk))
  refine evalOk_seq_k (eval_call_sigSign_sig hO hSig tO S b 14 13 _ (encodeEC spkPk) (hA12.get 13 rfl))
    fun spkSig e13 c13 ⟨he13, hSpkSigMem, hc13q, hc13Cost⟩ => ?_
  subst he13; have hA13 := hA12.update 14 (.bytes spkSig)
  refine evalOk_seq_k (eval_call_sampleKemKeyGen_sig hO hC tO S b hFuelKem 15 _)
    fun kp e14 c14 ⟨he14, hc14q, hc14Cost⟩ => ?_
  rcases kp with ⟨pqspkPk, pqspkSk⟩; subst he14
  refine evalOk_peel (n := 2) (hA13.update 15 (bytesPairToFVal (pqspkPk, pqspkSk))) rfl fun e15 hA15 => ?_
  refine evalOk_seq_pureStmt (eval_call_encodeKEM_sig (oracleSem := oracleSem) tO S b 18 16 _ pqspkPk (hA15.get 16 rfl)) ?_
  have hA16 := hA15.update 18 (.bytes (encodeKEM pqspkPk))
  refine evalOk_seq_k (eval_call_sigSign_sig hO hSig tO S b 19 18 _ (encodeKEM pqspkPk) (hA16.get 18 rfl))
    fun pqspkSig e17 c17 ⟨he17, hPqSigMem, hc17q, hc17Cost⟩ => ?_
  subst he17
  let bEntry : SpkBundleEntry := { spkSk, spkPk, spkSig, pqspkSk, pqspkPk, pqspkSig }
  have hSt' := sigGenSpk_struct_cons vs hSt u j hFindS bEntry sb'
  have hjU32 : (UInt32.ofNat j.val).toNat = j.val := uint32_ofNat_toNat_of_lt (Nat.lt_of_lt_of_le j.isLt hS.2.1)
  refine evalOk_block (hA16.update 19 (.bytes pqspkSig)) rfl rfl fun e18 hA18 => ?_
  refine ⟨by rw [hA18.get 0 rfl]; dsimp only [sigVMStateToFVal, preKeyBundleToFVal, keyIndRespToFVal, optToFVal]; rw [hjU32]; rfl,
    rfl, by rw [hBud]; exact Nat.le_succ sb', hSt',
    by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hc11q (Nat.add_le_add hc13q (Nat.add_le_add hc14q hc17q)),
    fun {maxB} hShort hShortSig hMax hInv => by
      have hSkLe := le_maxB_of_le_32 (Nat.le_of_eq hSkLen) hMax
      have hSpkPk14 := shortAns_x25519Base_len (hShort _ _ hSpkPkMem)
      have hSpkPkLe := le_maxB_of_le_2pow14 hSpkPk14 hMax
      have hSpkSigLe := le_maxB_of_le_2pow14 (shortAns_sigDdh_sig_len (hShortSig _ _ hSpkSigMem)) hMax
      obtain ⟨hc11s, hc11b, hc11h⟩ := hc11Cost hMax hSkLe
      obtain ⟨hc13s, hc13b, hc13h⟩ := hc13Cost hMax (by simp only [encodeEC, List.length_cons]; exact Nat.add_le_add_right hSpkPkLe 1)
      obtain ⟨hPqPk14, hPqSk14, hc14s, hc14b, hc14h⟩ := hc14Cost hShort hMax
      have hPqPkLe := le_maxB_of_le_2pow14 hPqPk14 hMax
      have hPqSkLe := le_maxB_of_le_2pow14 hPqSk14 hMax
      have hPqSigLe := le_maxB_of_le_2pow14 (shortAns_sigDdh_sig_len (hShortSig _ _ hPqSigMem)) hMax
      obtain ⟨hc17s, hc17b, hc17h⟩ := hc17Cost hMax (by simp only [encodeKEM, List.length_cons]; exact Nat.add_le_add_right hPqPkLe 1)
      have hU1 := primUnitStep_mono (maxB := maxB) (Nat.le_add_right cS 2)
      have hH1 := primUnitHeap_mono (maxB := maxB) (Nat.le_add_right cH 3)
      have hSum14 : spkPk.length + pqspkPk.length + 22 ≤ maxB :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hSpkPk14 hPqPk14) 22) (Nat.le_trans (nat_le_ble rfl) hMax)
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
      exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes hInv.prin_bytes
          (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hSkLe, hSpkPkLe, hPqSkLe, hPqPkLe⟩) (hInv.spk_bytes e))
          hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
        ⟨(hInv.prin_bytes _ hMemP).2, hSpkPkLe, hSpkSigLe, (fun _ h => nomatch h), hPqPkLe, hPqSigLe⟩,
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc11s hU1)
            (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc13s hU1) (Nat.add_le_add hc14s
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hc17s hU1) 37) 6) 2))) 6)) 33) 2)
          (linLe_sound [primUnitStep (cS + 2) maxB] (2 + (33 + (lv 0 + (6 + (lv 0 + (lv 0 + 66 + (2 + (6 + (lv 0 + 37))))))))) (ls 4 0 + 160) rfl),
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hc11b (Nat.add_le_add_left (Nat.add_le_add hc13b
            (Nat.add_le_add hc14b (Nat.add_le_add_left (Nat.add_le_add_right hc17b 20) _))) _)) 20)
          (Nat.le_trans (linLe_sound [primUnitBulk cB maxB, spkPk.length, pqspkPk.length]
              (20 + (lv 0 + (lv 1 + 1 + (lv 0 + (lv 0 + (lv 2 + 1 + (lv 0 + 20)))))))
              (ls 4 0 + (lv 1 + lv 2 + 22) + 64) rfl) (Nat.add_le_add_right (Nat.add_le_add_left hSum14 _) 64)),
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc11h hH1)
            (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc13h hH1) (Nat.add_le_add hc14h
              (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hc17h hH1) 72) _))) _)) 34) 24)
          (Nat.le_trans (linLe_sound [primUnitHeap (cH + 3) maxB, spkPk.length, pqspkPk.length]
              (24 + (34 + (lv 0 + (lv 1 + 6 + (lv 0 + (lv 0 + 64 + (lv 2 + 6 + (lv 0 + 72))))))))
              (ls 4 0 + (lv 1 + lv 2 + 22) + 220) rfl) (Nat.add_le_add_right (Nat.add_le_add_left hSum14 _) 220))⟩⟩

private theorem eval_genSpkOther {S : Setup} (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat} (hFuelKem : 1 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (uid : Nat) (uEntry : PrincipalEntry)
    (hFindS : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) = none)
    (hMemP : (uid, uEntry) ∈ vs.st.inner.fg.base.principals) {e7 : FEnv}
    (hA7 : EnvAgrees e7 [(0, sigVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
      (3, .list (vs.st.inner.fg.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
      (9, prinEntryToFVal uid uEntry)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) genSpkOtherStmt e7
      (do let spkSk ← sampleBytes 32
          let spkPk ← emitPrim (.x25519Base spkSk)
          let r1 ← sampleBytes 64
          let spkSig ← emitPrim (.sigSign uEntry.secIKAsign (encodeEC spkPk) r1)
          let (pqspkPk, pqspkSk) ← sampleKemKeyGenSpec emitPrim
          let r2 ← sampleBytes 64
          let pqspkSig ← emitPrim (.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) r2)
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let base' := { vs.st.inner.fg.base with
            spkBundles := ((u.val, j.val), bEntry) :: vs.st.inner.fg.base.spkBundles }
          let bundleOut : PreKeyBundleInput := {
            ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
            opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
          let vs' : SigVMState S := { vs with
            st := { vs.st with inner := { vs.st.inner with
              fg := { vs.st.inner.fg with base := base' } } } }
          return (vs', .bundleResp bundleOut))
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 4 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 4 * primUnitStep (cS + 2) maxB + 290 ∧
          c.bulk ≤ 4 * primUnitBulk cB maxB + maxB + 64 ∧
          c.heap ≤ 4 * primUnitHeap (cH + 3) maxB + maxB + 320)) := by
  have hSigEq : uEntry.secIKAsign = uEntry.secIKA0 := (hSt.prin_sig_eq _ hMemP).1
  dsimp only [genSpkOtherStmt]
  refine evalOk_peel (n := 1) hA7 rfl fun e8 hA8 => ?_
  have hA8' := hA8.rebind 10 (.bytes uEntry.secIKAsign) (by rw [hA8.get 10 rfl, hSigEq])
  refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
      bs.length = 32 ∧ e = Function.update e8 11 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
      (fun _ h => ⟨h, rfl, rfl⟩)) fun spkSk e9 c9 ⟨hSkLen, he9, hc9⟩ => ?_
  subst he9 hc9; have hA9 := hA8'.update 11 (.bytes spkSk)
  refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 12 11 _ spkSk (hA9.get 11 rfl))
    fun spkPk e10 c10 ⟨he10, hSpkPkMem, hc10q, hc10Cost⟩ => ?_
  subst he10; have hA10 := hA9.update 12 (.bytes spkPk)
  refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
      bs.length = 64 ∧ e = Function.update _ 13 (.bytes bs) ∧ c = { steps := 65, heap := 66 })
      (fun _ h => ⟨h, rfl, rfl⟩)) fun r1 e11 c11 ⟨hR1Len, he11, hc11⟩ => ?_
  subst he11 hc11; have hA11 := hA10.update 13 (.bytes r1)
  refine evalOk_seq_pureStmt (eval_call_encodeEC_sig (oracleSem := oracleSem) tO S b 14 12 _ spkPk (hA11.get 12 rfl)) ?_
  have hA12 := hA11.update 14 (.bytes (encodeEC spkPk))
  refine evalOk_seq_k (eval_call_primSigSign_sig hO hC tO S b 14 10 14 13 _
      uEntry.secIKAsign (encodeEC spkPk) r1 (hA12.get 10 rfl) (hA12.get 14 rfl) (hA12.get 13 rfl))
    fun spkSig e13 c13 ⟨he13, hSpkSigMem, hc13q, hc13Cost⟩ => ?_
  subst he13; have hA13 := hA12.update 14 (.bytes spkSig)
  refine evalOk_seq_k (eval_call_sampleKemKeyGen_sig hO hC tO S b hFuelKem 15 _)
    fun kp e14 c14 ⟨he14, hc14q, hc14Cost⟩ => ?_
  rcases kp with ⟨pqspkPk, pqspkSk⟩; subst he14
  refine evalOk_peel (n := 2) (hA13.update 15 (bytesPairToFVal (pqspkPk, pqspkSk))) rfl fun e15 hA15 => ?_
  refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
      bs.length = 64 ∧ e = Function.update e15 18 (.bytes bs) ∧ c = { steps := 65, heap := 66 })
      (fun _ h => ⟨h, rfl, rfl⟩)) fun r2 e16 c16 ⟨hR2Len, he16, hc16⟩ => ?_
  subst he16 hc16; have hA16 := hA15.update 18 (.bytes r2)
  refine evalOk_seq_pureStmt (eval_call_encodeKEM_sig (oracleSem := oracleSem) tO S b 19 16 _ pqspkPk (hA16.get 16 rfl)) ?_
  have hA17 := hA16.update 19 (.bytes (encodeKEM pqspkPk))
  refine evalOk_seq_k (eval_call_primSigSign_sig hO hC tO S b 19 10 19 18 _
      uEntry.secIKAsign (encodeKEM pqspkPk) r2 (hA17.get 10 rfl) (hA17.get 19 rfl) (hA17.get 18 rfl))
    fun pqspkSig e18 c18 ⟨he18, hPqSigMem, hc18q, hc18Cost⟩ => ?_
  subst he18
  let bEntry : SpkBundleEntry := { spkSk, spkPk, spkSig, pqspkSk, pqspkPk, pqspkSig }
  have hSt' := sigGenSpk_struct_cons vs hSt u j hFindS bEntry vs.st.inner.signBudget
  have hjU32 : (UInt32.ofNat j.val).toNat = j.val := uint32_ofNat_toNat_of_lt (Nat.lt_of_lt_of_le j.isLt hS.2.1)
  refine evalOk_block (hA17.update 19 (.bytes pqspkSig)) rfl rfl fun e19 hA19 => ?_
  refine ⟨by rw [hA19.get 0 rfl]; dsimp only [sigVMStateToFVal, preKeyBundleToFVal, keyIndRespToFVal, optToFVal]; rw [hjU32]; rfl,
    rfl, Nat.le_refl _, hSt',
    by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hc10q (Nat.add_le_add hc13q (Nat.add_le_add hc14q hc18q)),
    fun {maxB} hShort hMax hInv => by
      have hSecIkLe : uEntry.secIKAsign.length ≤ maxB := by rw [hSigEq]; exact (hInv.prin_bytes _ hMemP).1
      have hSkLe := le_maxB_of_le_32 (Nat.le_of_eq hSkLen) hMax
      have hR1Le := le_maxB_of_le_64 (Nat.le_of_eq hR1Len) hMax
      have hR2Le := le_maxB_of_le_64 (Nat.le_of_eq hR2Len) hMax
      have hSpkPk14 := shortAns_x25519Base_len (hShort _ _ hSpkPkMem)
      have hSpkPkLe := le_maxB_of_le_2pow14 hSpkPk14 hMax
      have hSpkSigLe := le_maxB_of_le_2pow14 (shortAns_sigSign_len (hShort _ _ hSpkSigMem)) hMax
      obtain ⟨hc10s, hc10b, hc10h⟩ := hc10Cost hMax hSkLe
      obtain ⟨hc13s, hc13b, hc13h⟩ := hc13Cost hMax hSecIkLe (by simp only [encodeEC, List.length_cons]; exact Nat.add_le_add_right hSpkPkLe 1) hR1Le
      obtain ⟨hPqPk14, hPqSk14, hc14s, hc14b, hc14h⟩ := hc14Cost hShort hMax
      have hPqPkLe := le_maxB_of_le_2pow14 hPqPk14 hMax
      have hPqSkLe := le_maxB_of_le_2pow14 hPqSk14 hMax
      have hPqSigLe := le_maxB_of_le_2pow14 (shortAns_sigSign_len (hShort _ _ hPqSigMem)) hMax
      obtain ⟨hc18s, hc18b, hc18h⟩ := hc18Cost hMax hSecIkLe (by simp only [encodeKEM, List.length_cons]; exact Nat.add_le_add_right hPqPkLe 1) hR2Le
      have hU1 := primUnitStep_mono (maxB := maxB) (Nat.le_add_right cS 2)
      have hH1 := primUnitHeap_mono (maxB := maxB) (Nat.le_add_right cH 3)
      have hSum14 : spkPk.length + pqspkPk.length + 22 ≤ maxB :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hSpkPk14 hPqPk14) 22) (Nat.le_trans (nat_le_ble rfl) hMax)
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
      exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes hInv.prin_bytes
          (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hSkLe, hSpkPkLe, hPqSkLe, hPqPkLe⟩) (hInv.spk_bytes e))
          hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
        ⟨(hInv.prin_bytes _ hMemP).2, hSpkPkLe, hSpkSigLe, (fun _ h => nomatch h), hPqPkLe, hPqSigLe⟩,
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc10s hU1)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc13s hU1) (Nat.add_le_add hc14s
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hc18s hU1) 37) 6) 65) 2))) 6) 65)) 33) 1)
          (linLe_sound [primUnitStep (cS + 2) maxB] (1 + (33 + (lv 0 + (65 + (6 + (lv 0 + (lv 0 + 66 + (2 + (65 + (6 + (lv 0 + 37))))))))))) (ls 4 0 + 290) rfl),
        Nat.le_trans (Nat.add_le_add hc10b (Nat.add_le_add_left (Nat.add_le_add hc13b
            (Nat.add_le_add hc14b (Nat.add_le_add_left (Nat.add_le_add_right hc18b 20) _))) _))
          (Nat.le_trans (linLe_sound [primUnitBulk cB maxB, spkPk.length, pqspkPk.length]
              (lv 0 + (lv 1 + 1 + (lv 0 + (lv 0 + (lv 2 + 1 + (lv 0 + 20))))))
              (ls 4 0 + (lv 1 + lv 2 + 22) + 64) rfl) (Nat.add_le_add_right (Nat.add_le_add_left hSum14 _) 64)),
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc10h hH1)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hc13h hH1) (Nat.add_le_add hc14h
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hc18h hH1) 72) _) 66))) _) 66)) 34)
          (Nat.le_trans (linLe_sound [primUnitHeap (cH + 3) maxB, spkPk.length, pqspkPk.length]
              (34 + (lv 0 + (66 + (lv 1 + 6 + (lv 0 + (lv 0 + 64 + (66 + (lv 2 + 6 + (lv 0 + 72)))))))))
              (ls 4 0 + (lv 1 + lv 2 + 22) + 320) rfl) (Nat.add_le_add_right (Nat.add_le_add_left hSum14 _) 320))⟩⟩

/-! ## Main Theorem: `eval_sigHandleGenSPKFn` -/

theorem eval_sigHandleGenSPKFn {S : Setup} (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (hSig : SigCostBounded qCostSig cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleGenSPKFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val])
      (sigHandleGenSPKSpec emitPrim emitSig vs u j)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 4 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 24 * mOn + 4 * primUnitStep (cS + 2) maxB + 360 ∧
          c.bulk ≤ 4 * primUnitBulk cB maxB + maxB + 64 ∧
          c.heap ≤ 28 * mOn + 4 * primUnitHeap (cH + 3) maxB + maxB + 400)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuel1 : mOn + 1 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hFuelSpk : vs.st.inner.fg.base.spkBundles.length ≤ fuel' := Nat.le_trans hSt.spk_len_on (Nat.le_trans (Nat.le_succ mOn) hFuel1)
  have hFuelPrin : vs.st.inner.fg.base.principals.length ≤ fuel' := Nat.le_trans hSt.prin_len_on (Nat.le_trans (Nat.le_succ mOn) hFuel1)
  have hFuelKem : 1 ≤ fuel' := Nat.le_trans (Nat.le_add_left 1 mOn) hFuel1
  dsimp only [sigHandleGenSPKFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val]) rfl fun e1 hA1 => ?_
  obtain ⟨eS, cS1, hSBody, hS0, hSSteps, hSBulk, hSQ, hSHeap⟩ :=
    eval_findSpkByKeyFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.spkBundles u.val j.val hFuelSpk
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSpkByKey tO S b) rfl
    (by simp only [List.map, hA1.get 3 rfl, hA1.get 1 rfl, hA1.get 2 rfl]; exact hSBody)) ?_
  have hSStepsM : cS1.steps ≤ 14 * mOn + 10 := Nat.le_trans hSSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spk_len_on) 10)
  have hSHeapM : cS1.heap ≤ 16 * mOn + 12 := Nat.le_trans hSHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spk_len_on) 12)
  cases hFindS : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | some p =>
    refine evalOk_peel (n := 3) ((hA1.update 4 (eS 0)).rebind 4 (.tagged 1 (spkEntryToFVal p.1 p.2)) (by rw [Function.update_self, hS0, hFindS]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 7 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleGenSPKSpec]; rw [hFindS]; rfl) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hSQ, hSBulk, Nat.zero_add, Nat.add_zero]
        exact ⟨hA4.get 0 rfl, trivial, Nat.le_refl _, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 4,
          fun _ _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSStepsM 5) 9) 1)
              (linLe_sound [mOn, primUnitStep (cS + 2) _] (1 + (5 + (ls 14 0 + 10) + 9)) (ls 24 0 + ls 4 1 + 360) rfl),
            Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add_right hSHeapM 14)
              (linLe_sound [mOn, primUnitHeap (cH + 3) _, _] (ls 16 0 + 12 + 14) (ls 28 0 + ls 4 1 + lv 2 + 400) rfl)⟩⟩)
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 4 (eS 0)).rebind 4 (.tagged 0 .unit) (by rw [Function.update_self, hS0, hFindS]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 7 rfl) (evalOk_peel (n := 1) hA3 rfl fun e4 hA4 => ?_)
    obtain ⟨eP, cP, hPBody, hP0, hPSteps, hPBulk, hPQ, hPHeap⟩ :=
      eval_findPrinByIdFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.principals u.val hFuelPrin
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findPrinById tO S b) rfl
      (by simp only [List.map, hA4.get 8 rfl, hA4.get 1 rfl]; exact hPBody)) ?_
    have hPStepsM : cP.steps ≤ 10 * mOn + 10 := Nat.le_trans hPSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prin_len_on) 10)
    have hPHeapM : cP.heap ≤ 12 * mOn + 12 := Nat.le_trans hPHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prin_len_on) 12)
    cases hFindP : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
    | none =>
      refine evalOk_peel (n := 2) ((hA4.update 9 (eP 0)).rebind 9 (.tagged 0 .unit) (by rw [Function.update_self, hP0, hFindP]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_false (hA6.get 7 rfl) (evalOk_block hA6 rfl (by dsimp only [sigHandleGenSPKSpec]; rw [hFindS, hFindP]; rfl) fun e7 hA7 => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hSQ, hPQ, hSBulk, hPBulk, Nat.zero_add, Nat.add_zero]
          exact ⟨hA7.get 0 rfl, trivial, Nat.le_refl _, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 4,
            fun _ _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
              Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSStepsM 5)
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hPStepsM 4) 8) 1) 1) 3)) 1)
                (linLe_sound [mOn, primUnitStep (cS + 2) _] (1 + (5 + (ls 14 0 + 10) + (3 + (1 + (1 + (4 + (ls 10 0 + 10) + 8)))))) (ls 24 0 + ls 4 1 + 360) rfl),
              Nat.zero_le _,
              Nat.le_trans (Nat.add_le_add hSHeapM (Nat.add_le_add_left (Nat.add_le_add_right hPHeapM 12) 6))
                (linLe_sound [mOn, primUnitHeap (cH + 3) _, _] (ls 16 0 + 12 + (6 + (ls 12 0 + 12 + 12))) (ls 28 0 + ls 4 1 + lv 2 + 400) rfl)⟩⟩)
    | some p =>
      rcases p with ⟨uid, uEntry⟩
      have hMemP : (uid, uEntry) ∈ vs.st.inner.fg.base.principals := List.mem_of_find?_eq_some hFindP
      refine evalOk_peel (n := 2) ((hA4.update 9 (eP 0)).rebind 9 (.tagged 1 (prinEntryToFVal uid uEntry)) (by rw [Function.update_self, hP0, hFindP]; rfl)) rfl fun e6 hA6 =>
        EvalOk.ifTrue_true (hA6.get 7 rfl) ?_
      have hDoOther : ∀ {e7} {c7 : FCost},
          EnvAgrees e7 [(0, sigVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
            (3, .list (vs.st.inner.fg.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
            (9, prinEntryToFVal uid uEntry)] →
          optNatMatches vs.st.resolvedPrin? u.val = false →
          c7.q = 0 → c7.bulk = 0 → c7.steps ≤ 8 → c7.heap ≤ 8 →
          EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) genSpkOtherStmt e7
            (sigHandleGenSPKSpec emitPrim emitSig vs u j)
            (fun r e' cw => let c := ({ steps := 1 } + ({ steps := 5 } + cS1 + ({ steps := 3, heap := 6 } +
                ({ steps := 1 } + ({ steps := 1 } + ({ steps := 4 } + cP + ({ steps := 2, heap := 4 } +
                ({ steps := 1 } + (c7 + ({ steps := 1 } + cw))))))))))
              e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
              r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
              r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
              SigVMStructInv S (mOn + 1) mOff r.1 ∧ c.q ≤ 4 ∧
              (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
                SigVMInv S mOn mOff maxB vs →
                SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
                c.steps ≤ 24 * mOn + 4 * primUnitStep (cS + 2) maxB + 360 ∧
                c.bulk ≤ 4 * primUnitBulk cB maxB + maxB + 64 ∧
                c.heap ≤ 28 * mOn + 4 * primUnitHeap (cH + 3) maxB + maxB + 400)) :=
        fun hA7 hTgt h7q h7b h7s h7h =>
          (eval_genSpkOther hS hO hC tO b hFuelKem vs hSt u j uid uEntry hFindS hMemP hA7).conseq
            (by dsimp only [sigHandleGenSPKSpec]; rw [hFindS, hFindP, hTgt]; rfl)
            fun r e' cw ⟨he'0, hTgtP, hSb, hSt', hqW, hInvW⟩ => by
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                hSQ, hPQ, h7q, hSBulk, hPBulk, h7b, Nat.zero_add, Nat.add_zero]
              refine ⟨he'0, hTgtP, hSb, hSt', hqW, fun {maxB} hShort _ hMax hInv => ?_⟩
              obtain ⟨hInv', hResp, hSw, hBw, hHw⟩ := hInvW hShort hMax hInv
              exact ⟨hInv', hResp,
                Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSStepsM 5)
                    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPStepsM 4)
                      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add h7s (Nat.add_le_add_left hSw 1)) 1) 2)) 1) 1) 3)) 1)
                  (linLe_sound [mOn, primUnitStep (cS + 2) maxB]
                    (1 + (5 + (ls 14 0 + 10) + (3 + (1 + (1 + (4 + (ls 10 0 + 10) + (2 + (1 + (8 + (1 + (ls 4 1 + 290)))))))))))
                    (ls 24 0 + ls 4 1 + 360) rfl),
                hBw,
                Nat.le_trans (Nat.add_le_add hSHeapM (Nat.add_le_add_left (Nat.add_le_add hPHeapM
                    (Nat.add_le_add_left (Nat.add_le_add h7h hHw) 4)) 6))
                  (linLe_sound [mOn, primUnitHeap (cH + 3) maxB, maxB]
                    (ls 16 0 + 12 + (6 + (ls 12 0 + 12 + (4 + (8 + (ls 4 1 + lv 2 + 320))))))
                    (ls 28 0 + ls 4 1 + lv 2 + 400) rfl)⟩
      cases hRes : vs.st.resolvedPrin? with
      | none =>
        refine evalOk_peel (n := 5) (hA6.rebind 0 (sigVMStateToFVal { vs with st := { vs.st with resolvedPrin? := none } })
            (by rw [hA6.get 0 rfl]; dsimp only [sigVMStateToFVal]; rw [hRes])) rfl fun e7 hA7 =>
          EvalOk.ifTrue_false (hA7.get 7 rfl)
            (hDoOther (.cons (by rw [hA7.get 0 rfl]; dsimp only [sigVMStateToFVal]; rw [hRes])
              (.cons (hA7.get 1 rfl) (.cons (hA7.get 2 rfl) (.cons (hA7.get 3 rfl) (.cons (hA7.get 9 rfl) .nil)))))
              (by rw [hRes]; rfl) rfl rfl (nat_le_ble rfl) (nat_le_ble rfl))
      | some tp =>
        refine evalOk_peel (n := 5) (hA6.rebind 0 (sigVMStateToFVal { vs with st := { vs.st with resolvedPrin? := some tp } })
            (by rw [hA6.get 0 rfl]; dsimp only [sigVMStateToFVal]; rw [hRes])) rfl fun e7 hA7 => ?_
        have hA70 : e7 0 = sigVMStateToFVal vs := by rw [hA7.get 0 rfl]; dsimp only [sigVMStateToFVal]; rw [hRes]
        have hA77 : e7 7 = .bool (optNatMatches vs.st.resolvedPrin? u.val) := by
          rw [hA7.get 7 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [hRes]; rfl
        cases hTgt : optNatMatches vs.st.resolvedPrin? u.val with
        | false =>
          refine EvalOk.ifTrue_false (by rw [hA77, hTgt])
            (hDoOther (.cons hA70 (.cons (hA7.get 1 rfl) (.cons (hA7.get 2 rfl) (.cons (hA7.get 3 rfl) (.cons (hA7.get 9 rfl) .nil)))))
              hTgt rfl rfl (nat_le_ble rfl) (nat_le_ble rfl))
        | true =>
          refine EvalOk.ifTrue_true (by rw [hA77, hTgt]) (evalOk_peel (n := 3) (hA7.rebind 0 (sigVMStateToFVal vs) hA70) rfl fun e8 hA8 => ?_)
          cases hBud : vs.st.inner.signBudget with
          | zero =>
            refine EvalOk.ifTrue_true (by rw [hA8.get 12 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [hBud]; rfl)
              (evalOk_block hA8 rfl (by dsimp only [sigHandleGenSPKSpec]; rw [hFindS, hFindP, hTgt, hBud]; rfl) fun e9 hA9 => by
                simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                  hSQ, hPQ, hSBulk, hPBulk, Nat.zero_add, Nat.add_zero]
                exact ⟨hA9.get 0 rfl, trivial, Nat.le_of_eq hBud, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 4,
                  fun _ _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
                    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSStepsM 5)
                        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPStepsM 4)
                          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (nat_le_ble rfl : 1 + 5 ≤ 6) 3) 1) 7) 3)) 1) 1) 3)) 1)
                      (linLe_sound [mOn, primUnitStep (cS + 2) _]
                        (1 + (5 + (ls 14 0 + 10) + (3 + (1 + (1 + (4 + (ls 10 0 + 10) + (3 + (7 + (1 + (3 + 6))))))))))
                        (ls 24 0 + ls 4 1 + 360) rfl),
                    Nat.zero_le _,
                    Nat.le_trans (Nat.add_le_add hSHeapM (Nat.add_le_add_left (Nat.add_le_add hPHeapM (Nat.add_le_add_left (nat_le_ble rfl : 6 + (4 + 8) ≤ 20) 4)) 6))
                      (linLe_sound [mOn, primUnitHeap (cH + 3) _, _] (ls 16 0 + 12 + (6 + (ls 12 0 + 12 + (4 + 20)))) (ls 28 0 + ls 4 1 + lv 2 + 400) rfl)⟩⟩)
          | succ sb' =>
            have hA8' : EnvAgrees e8 [(0, sigVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
                (3, .list (vs.st.inner.fg.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
                (6, .nat 1), (9, prinEntryToFVal uid uEntry), (10, .nat (sb' + 1))] :=
              .cons (hA8.get 0 rfl) (.cons (hA8.get 1 rfl) (.cons (hA8.get 2 rfl) (.cons (hA8.get 3 rfl)
                (.cons (hA8.get 6 rfl) (.cons (hA8.get 9 rfl) (.cons (by rw [hA8.get 10 rfl, hBud]) .nil))))))
            refine EvalOk.ifTrue_false (by rw [hA8.get 12 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [hBud]; rfl)
              ((eval_genSpkTargetWork hS hO hC hSig tO b hFuelKem vs hSt u j uid uEntry sb' hFindS hMemP hBud hA8').conseq
                (by dsimp only [sigHandleGenSPKSpec]; rw [hFindS, hFindP, hTgt, hBud]; rfl)
                fun r e' cw ⟨he'0, hTgtP, hSb, hSt', hqW, hInvW⟩ => by
                  simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                    hSQ, hPQ, hSBulk, hPBulk, Nat.zero_add, Nat.add_zero]
                  refine ⟨he'0, hTgtP, hBud ▸ hSb, hSt', hqW, fun {maxB} hShort hShortSig hMax hInv => ?_⟩
                  obtain ⟨hInv', hResp, hSw, hBw, hHw⟩ := hInvW hShort hShortSig hMax hInv
                  exact ⟨hInv', hResp,
                    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSStepsM 5)
                        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPStepsM 4)
                          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hSw 1) 3) 1) 7) 1) 2)) 1) 1) 3)) 1)
                      (linLe_sound [mOn, primUnitStep (cS + 2) maxB]
                        (1 + (5 + (ls 14 0 + 10) + (3 + (1 + (1 + (4 + (ls 10 0 + 10) + (2 + (1 + (7 + (1 + (3 + (1 + (ls 4 1 + 160)))))))))))))
                        (ls 24 0 + ls 4 1 + 360) rfl),
                    hBw,
                    Nat.le_trans (Nat.add_le_add hSHeapM (Nat.add_le_add_left (Nat.add_le_add hPHeapM
                        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hHw 4) 6) 4)) 6))
                      (linLe_sound [mOn, primUnitHeap (cH + 3) maxB, maxB]
                        (ls 16 0 + 12 + (6 + (ls 12 0 + 12 + (4 + (6 + (4 + (ls 4 1 + lv 2 + 220)))))))
                        (ls 28 0 + ls 4 1 + lv 2 + 400) rfl)⟩)

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigGenSpkEval
