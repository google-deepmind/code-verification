/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiSpecs
public import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import GeneratedLean.VDec.SpqrV5TopRecvDecomp
import ProofLib.Arm64.V5

/-!
# SPQR v1.6.0 Machine-Code Proof of **Export 32** `spqr::recv` (`TopApi`)

Top-level ProofLib V5 assembly of `TopApiVDecBase`, `TopApiVDecPreamble`, `TopApiVDecNegotiate`,
`TopApiVDecV1`, `TopApiVDecCleanup`, and `TopApiReloc` proving **Export 32** `spqrRecvSym`
(`spqrRecvAtom`, `spqr::recv`) against `spqrRecvSpec` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApi

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsToUninit
  pure_sepConj_elim_left sepConj_comm sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement SpqrTopApiCodeCtx)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv topApiEntrySym topApiProg topApiExt topApiStackOf
  topApiProgLinked topApi_stackNeed_eq spqrTopRecv_l2_allocas
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (negotiate_b17)
open ProofLib.Arm64.V5 (abiCallOk_of_wpProgCall_sret_first)
open ProofLib.Core.V5 (wpProgCall_enter midAllocaRes)

/-- Verifies **Export 32** `spqrRecvSym` (`spqr::recv`) against `spqrRecvSpec`. -/
theorem spqr_recv_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8))
    (extraPre : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrTopApiPlacement pl)
    (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hstate_lt : stateBs.length < 2 ^ 32)
    (hmax : physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        extraPre extraPre physAvail slotsAvail
        (recvPhysNeed d stateBs msgBs)
        (recvSlotsNeed d stateBs msgBs)
        (recvStackNeed d)) := by
  have hsym : (topApiExt F K pl m d).symAddr topApiEntrySym = pl.symAddr spqrRecvSym := by
    dsimp only [topApiExt, topApiEntrySym, TopApiVDecBase.topApiSymAddr, TopApiVDecBase.topApiSymAddrHi]
    exact hpl.sym_recv.symm
  rw [← hsym]
  let spec := spqrRecvSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
    extraPre extraPre physAvail slotsAvail
    (recvPhysNeed d stateBs msgBs)
    (recvSlotsNeed d stateBs msgBs)
    (recvStackNeed d)
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    spec.pre (TopApiVDecBase.topApiRegsOf xs x8)
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    spec.post (TopApiVDecBase.topApiRegsOf xs x8) (TopApiVDecBase.topApiRegsOf xs x8)
  refine abiCallOk_of_wpProgCall_sret_first (sym := topApiEntrySym) (ccId := 0) (nArgs := 2) (tp := 0#64)
    (topApiProgLinked F K m d hpl hcode) rfl
    (by dsimp only [spec, spqrRecvSpec, topApiStackOf, topApiEntrySym]; rw [topApi_stackNeed_eq d]; exact le_rfl)
    preFn postFn
    (fun rb => by
      dsimp only [preFn, spec, spqrRecvSpec, TopApiVDecBase.topApiRegsOf,
        ProofLib.Arm64.V5.aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      exact Entails.rfl)
    (fun rb rb' => by
      dsimp only [postFn, spec, spqrRecvSpec]
      exact Entails.rfl)
    (fun sret xs hxs => ?_)
  rcases xs with _ | ⟨stVec, _ | ⟨msgVec, _ | _⟩⟩
  · simp at hxs
  · simp at hxs
  · dsimp only [preFn, postFn, spec, spqrRecvSpec, TopApiVDecBase.topApiRegsOf,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map]
    rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd,
        hmsg_nz, hmsg_al, hmsg_bnd, hsret_nz, hsret_al, hsret_bnd, _, hmsg_lt61,
        hno_panic, hphys, hslots⟩ => ?_
    subst stVec; subst msgVec; subst sret
    change ProofLib.Arm64.V4.arm64V4Arch.logic.Entails _ _
    refine wpProgCall_enter (A := ProofLib.Arm64.V4.arm64V4Arch) (P := topApiProg) (sym := topApiEntrySym)
      (mf := ⟨GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2, 0, TopApiVDecBase.TopApiAbOk⟩)
      rfl rfl (fun ab hab => ?_)
    let e : TopApiVDecEnv F K m d :=
      { ab := ab
        hab := hab
        stateVecPtr := stateVecPtr
        msgVecPtr := msgVecPtr
        sretPtr := sretPtr
        dqSt := dqSt
        dqMsg := dqMsg
        stateBs := stateBs
        msgBs := msgBs
        extraPre := extraPre
        physAvail := physAvail
        slotsAvail := slotsAvail
        hpl := hpl
        hcode := hcode
        hlog := hlog
        hst_nz := hst_nz
        hst_al := hst_al
        hst_bnd := hst_bnd
        hmsg_nz := hmsg_nz
        hmsg_al := hmsg_al
        hmsg_bnd := hmsg_bnd
        hsret_nz := hsret_nz
        hsret_al := hsret_al
        hsret_bnd := hsret_bnd
        hstate_lt32 := hstate_lt
        hmsg_lt61 := hmsg_lt61
        hno_panic := hno_panic
        hphys := hphys
        hslots := hslots
        hmax := hmax
        hrel := recvRelocFacts_ok F m.Block }
    have hAlloc : midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic
        GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2.allocas ab =
        (⌜(ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (e.ab 0) 4896 ∗ emp) := by
      rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, spqrTopRecv_l2_allocas]
      rfl
    have hEntry : GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2.entry = 0 := rfl
    have hBody := preamble_b0 e fun mp remPtr msgRest hmp hrem_lt hrem_ne hrepack =>
      negotiate_b17 e hmp hrem_lt hrem_ne hrepack
    have hPostMono : ∀ vs, e.retPost vs ⊢
        |==> (ProofLib.Arm64.V4.allocaRes GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2.allocas ab ∗
          ProofLib.Arm64.V4.Bridges.matchGprList 0 vs fun _ =>
            postFn sretPtr [stateVecPtr, msgVecPtr]) := fun vs => by
      dsimp only [TopApiVDecEnv.retPost, TopApiVDecEnv.post, TopApiVDecEnv.spec,
        postFn, spec, spqrRecvSpec, TopApiVDecEnv.ab0]
      refine AtomSep.bupd_mono (AtomSep.sepConj_mono_right _ ?_)
      cases vs with
      | nil =>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ pa')
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ sa')
        refine pure_sepConj_elim_left fun h => AtomSep.pure_sepConj_intro_left h ?_
        dsimp only [e, TopApiVDecEnv.frame]
        exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (AtomSep.sepConj_elim_right _ _)
      | cons _ _ =>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        exact Entails.rfl
    dsimp only [ProofLib.V4.wpFnTerm]
    rw [hEntry]
    change (_ ∗ midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic
      GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2.allocas ab) ⊢ _
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    refine Entails.trans ?_ (Entails.trans hBody
      (ProofLib.Arm64.V5.wpBlockTerm_mono_sep hPostMono hPostMono rfl))
    rw [← ProofLib.Arm64.V5.midAllocaRes_arm64_eq, hAlloc]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    dsimp only [e, TopApiVDecEnv.frame]; sep_frame
  · simp at hxs

end LibsignalBinary.Proofs.Spqr.TopApi
