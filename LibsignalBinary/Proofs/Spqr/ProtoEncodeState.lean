/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.ABI.V2
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecEntry
import GeneratedLean.VDec.SpqrPqEncodeToVecDecomp

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Top-Level Contract (`ProtoEncodeState`)

Proves the `0-sorry` `AbiCallOk` contract `pq_ratchet_state_encode_to_vec_atom_ok` matching
`ProtoCodecDefs.pqRatchetEncodeToVecSpec` for `pqRatchetEncodeToVecAtom` via ProofLib V2 lifting
(`ProtoEncodeStateVDecBase` + `ProtoEncodeStateVDecEntry`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeState

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (abiCallOk_of_fnSpecAt CallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (liftFn_sound_liveVen_deadBlocks_withInv)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  deadPqEncBlocks pqEncIR pqEnc_liveOffs_sub pqEnc_noGot pqEnc_entry0 pqEnc_strong pqEnc_chkShape
  PqEncDeps abiCallOk_with_roData
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecEntry (
  pqRatchetEncodeToVecV2Spec b0_encode_to_vec_ok
)
open GeneratedLean.VDec.SpqrPqEncodeToVecDecomp (
  spqrPqEncodeToVecMachCFG spqrPqEncodeToVecHints spqrPqEncodeToVecIR
  spqrPqEncodeToVec_decompiled
)

export LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  pqRatchetEncodePhysNeed_le_reserveStepPhys pqRatchetEncodeSlotsNeed_le_32
)

/-- Top-level `AbiCallOk` contract for `<PqRatchetState as prost::Message>::encode_to_vec`
(`pqRatchetEncodeToVecAtom`), producing `Proto.encodeState st` in a freshly allocated `Vec<u8>`. -/
theorem pq_ratchet_state_encode_to_vec_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtoEncodePlacement pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed := by omega)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed := by omega)
    (hstack : pqRatchetEncodeStackNeed allocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl :=
    Entails.trans hctx (by
      unfold ProtoEncodeCodeCtx
      exact Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl ∗ _)
        (AtomSep.sepConj_elim_left _ _))
  have hro : ctx ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl :=
    Entails.trans hctx (by
      unfold ProtoEncodeCodeCtx
      exact Entails.trans (by sep_perm : _ ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl ∗ _)
        (AtomSep.sepConj_elim_left _ _))
  let deps : PqEncDeps m ctx dq physAvail slotsAvail allocStackNeed :=
    ⟨hpl, hsym_memcpy, hctx, hmemcpy, hshim, halloc⟩
  have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id)
      (pqRatchetEncodeToVecV2Spec pl m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed (pqRatchetEncodeStackNeed allocStackNeed)) := by
    refine liftFn_sound_liveVen_deadBlocks_withInv
      (VDec.IR.AllocaBaseBoundsOk pqEncIR.allocas)
      pqRatchetEncodeToVecAtom spqrPqEncodeToVecMachCFG spqrPqEncodeToVecHints spqrPqEncodeToVecIR
      (pqRatchetEncodeToVecV2Spec pl m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed (pqRatchetEncodeStackNeed allocStackNeed))
      deadPqEncBlocks (max 176 allocStackNeed)
      hcode
      (fun off hoff => veneer_none_of_all hpl.ven_encode_to_vec (pqEnc_liveOffs_sub off hoff))
      spqrPqEncodeToVec_decompiled
      (fun sp0 hvalid hcap _hsp hva i sz hi => by
        have hnonnull : ({ spqrPqEncodeToVecHints.layout with maxCalleeStack := max 176 allocStackNeed } :
            VDec.Lift.FrameLayout).allAllocasNonNull = true :=
          VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _
            (by decide) (by dsimp only [spqrPqEncodeToVecHints]; omega)
        have hi' : spqrPqEncodeToVecHints.layout.allocaSizes[i]? = some sz := hi
        exact ⟨(VDec.Lift.allocaBaseOf_nonNull
            (lay := { spqrPqEncodeToVecHints.layout with maxCalleeStack := max 176 allocStackNeed })
            (sp0 := sp0) (i := i) (sz := sz)
            hvalid hnonnull hcap hi').2,
          hva i sz hi'⟩)
      (b0_encode_to_vec_ok m outVecPtr selfPtr dq st
        physAvail slotsAvail allocStackNeed physNeed slotsNeed
        (pqRatchetEncodeStackNeed allocStackNeed) deps hmax hphys hslots)
      (by dsimp only [pqRatchetEncodeToVecV2Spec, CallSpec.fn2_void, AtomSep.ABI.V2.CallSig.c,
            pqRatchetEncodeStackNeed, spqrPqEncodeToVecHints])
      pqEnc_noGot pqEnc_entry0 pqEnc_chkShape pqEnc_strong
  have hok_base : AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed (pqRatchetEncodeStackNeed allocStackNeed)) := by
    refine abiCallOk_with_roData hro ?_
    refine AtomSep.AbiCallOk.conseq ?_ ?_ ?_ (abiCallOk_of_fnSpecAt hfn)
    · exact Nat.le_refl _
    · intro rb
      dsimp only [pqRatchetEncodeToVecSpec, pqRatchetEncodeToVecV2Spec, CallSpec.fn2_void,
        AtomSep.ABI.V2.CallSpec.toAbiSpec, AtomSep.ABI.V2.CallSig.readArgs,
        AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.argLocs]
      rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] by
        simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]]
      dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
        CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      sep_perm
    · intro _ _
      dsimp only [pqRatchetEncodeToVecSpec, pqRatchetEncodeToVecV2Spec, CallSpec.fn2_void,
        AtomSep.ABI.V2.CallSpec.toAbiSpec]
      exact Entails.rfl
  exact fun rb cap hsp hcap => hok_base rb cap hsp (Nat.le_trans hstack hcap)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeState
