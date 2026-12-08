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
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# SPQR v1.6.0 Machine-Code Proof of **Export 32** `spqr::recv` (`TopApi`)

Top-level VDec assembly of `TopApiVDecBase`, `TopApiVDecPreamble`, `TopApiVDecNegotiate`,
`TopApiVDecV1`, `TopApiVDecCleanup`, and `TopApiReloc` proving **Export 32** `spqrRecvSym`
(`spqrRecvAtom`, `spqr::recv`) against `spqrRecvSpec` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApi

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement SpqrTopApiCodeCtx)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv topApiMcs topApiMcs_pos topApi_stackNeed_eq
  topApiCallees topApiCallees_ok
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (negotiate_b17)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
  spqrTopRecv_decompiled spqrTopRecv_all64
)
open VDec.IR (IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpecSret abiCallPreSret packArgsSret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
)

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
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  rw [hpl.sym_recv]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
    (topApiCallees F K pl m d) _ 2 0 (topApiMcs d)
    hcode_recv spqrTopRecv_decompiled spqrTopRecv_all64
    rfl rfl rfl (topApi_stackNeed_eq d) {}
    (topApiCallees_ok F K m d hpl) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (topApiMcs_pos d))
  intro ab args hab
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩
  · dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, Option.elim]
    ir_pure_left h; exact h.elim
  · dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]
    cases v0 <;> (dsimp only [packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 <;> cases v1 <;> (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 with
    | i64 sret =>
      cases v1 with
      | i64 stVec =>
        cases v2 with
        | i64 msgVec =>
          dsimp only [abiCallSpecSret, abiCallPreSret]
          rw [VDec.Lift.packArgsSret_2]
          dsimp only [Option.elim, spqrRecvSpec]
          ir_pure_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd,
            hsret_nz, hsret_al, hsret_bnd, _, hmsg_lt61, hno_panic, hphys, hslots⟩
          subst stVec; subst msgVec; subst sret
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
          exact IRReaches.conseq
            (by dsimp only [e, TopApiVDecEnv.frame, spqrTopRecvIR, allocasUninit]; sep_frame)
            (preamble_b0 e fun mp remPtr msgRest hmp hrem_lt hrem_ne hrepack =>
              negotiate_b17 e hmp hrem_lt hrem_ne hrepack)
        | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
      | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
    | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
  · cases v0 <;> cases v1 <;> cases v2 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)

end LibsignalBinary.Proofs.Spqr.TopApi
