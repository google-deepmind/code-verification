/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiSpecs
public import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiCleanup
import LibsignalBinary.Proofs.Spqr.TopApiPreamble
import LibsignalBinary.Proofs.Spqr.TopApiNegotiate
import LibsignalBinary.Proofs.Spqr.TopApiV1

/-!
# SPQR v1.6.0 Machine-Code Proof of **Export 32** `spqr::recv` (`TopApi`)

Top-level assembly of `TopApiPreamble`, `TopApiNegotiate`, `TopApiV1`, `TopApiCleanup`, and
`TopApiReloc` proving **Export 32** `spqrRecvSym` (`spqrRecvAtom`, `spqr::recv`) against
`spqrRecvSpec` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApi

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  StackBelow Reaches
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement SpqrTopApiCodeCtx)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiCleanup (
  recv_at_418 recv_at_9f4 recv_at_3c0 recv_at_3b0 recv_at_3a8
  recv_at_370 recv_at_364 recv_at_9cc recv_at_a50
)
open LibsignalBinary.Proofs.Spqr.TopApiPreamble (recv_from_entry)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiate (recv_at_138)
open LibsignalBinary.Proofs.Spqr.TopApiV1 (recv_at_604)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun h => ?_
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem reaches_stackBelow_bound_3rd {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {cap : Nat} {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : cap ≤ sp.toNat → Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right A (sepConj_mono_right B
      (sepConj_mono_left rest (stackBelow_dup_bound sp cap)))) ?_
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ (⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap) ∗ rest) ⊢
    ⌜cap ≤ sp.toNat⌝ ∗ (A ∗ B ∗ StackBelow sp cap ∗ rest)) ?_
  exact Reaches.pure_left hk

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
  have hro_a0 : ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_b0 : ctx ⊢ RODataAtomLoaded cst16_offb0Atom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  rw [hpl.sym_recv]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrRecvSpec]
  refine reaches_pull_pure_4 fun
    ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd,
     hsret_nz, hsret_al, hsret_bnd, _, hmsg_lt61, hno_panic, hphys, hslots⟩ => ?_
  refine reaches_stackBelow_bound_3rd fun hcap_sp => ?_
  have hsp_bound : 0x1380 ≤ rb.sp.toNat := by
    dsimp only [recvStackNeed] at hcap_sp
    omega
  let e : RecvEnv F K onExit pl ctx m d :=
    { rb := rb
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
      hcode := hcode_recv
      hro_a0 := hro_a0
      hro_b0 := hro_b0
      hlog := hlog
      hx0 := hx0
      hx1 := hx1
      hx8 := hx8
      hsp := hsp
      hsp_bound := hsp_bound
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
      hmax := hmax }
  have hrel := recvRelocFacts_ok F m.Block
  exact recv_from_entry m d e
    (recv_at_418 e)
    (recv_at_138 m d e hrel
      (recv_at_418 e) (recv_at_9f4 e) (recv_at_3b0 e) (recv_at_3c0 e)
      (recv_at_3a8 e) (recv_at_364 e)
      (recv_at_604 m d e hrel (recv_at_370 e) (recv_at_9cc e) (recv_at_a50 e)))

end LibsignalBinary.Proofs.Spqr.TopApi
