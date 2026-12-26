/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyAddChunk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsg -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolySortedSet
/-! # SPQR v1.6.0 Polynomial Subsystem Facade (`LibsignalBinary.Proofs.Spqr.Poly`)
Bundles `PolyPlacement`, primary-atom `PolyLoadedCtx`, and **Exports 16–20** + codec/grow/drop contracts in
[LibsignalBinary](../../../README.md). -/
set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Spqr.Poly
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsToU8 ptsToUninit Reaches
  sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder ProtoPolynomialEncoder PolyDecoder ProtoPolynomialDecoder SortedSetPt Chunk EncodingError PolynomialError)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyEncoderEncodeBytesSym spqrPolyEncoderNextChunkSym spqrPolyDecoderAddChunkSym
  spqrPolyDecoderDecodedMsgSym spqrGrowOneGf16Sym spqrGrowOnePtSym spqrGrowOnePtSliceSym spqrGrowOnePolySym PolyDecoderOwn SortedSetSliceOwn)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuCodeCtx SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16 (Gf16CodeCtx)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecCodeCtx rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_ptslice_fresh_sym_ok grow_one_ptslice_grow_sym_ok grow_one_poly_fresh_sym_ok grow_one_poly_grow_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolyBase (dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueSortedSet16Atom dropGlueProtoPolyEncoderAtom
  polyComputeAtAtom polyLagrangePrepAtom polyLagrangeCompAtom polyEncoderIntoPbAtom polyEncoderFromPbAtom polyDecoderIntoPbAtom
  polyDecoderFromPbAtom polyEncoderEncodeBytesAtom polyEncoderNextChunkAtom polyDecoderAddChunkAtom polyDecoderDecodedMsgAtom PolyDecoderWf SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyDrop (dropGlueProtoPolyEncoderSpec drop_glue_proto_poly_encoder_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (dropGlueFlat16Spec dropGluePolyEncoderSpec drop_glue_poly16_atom_ok drop_glue_sorted_set16_atom_ok drop_glue_poly_encoder_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyEval (SpqrPolyEvalCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (SpqrPolyInterpCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (SpqrPolyEncodeBytesPlacement SpqrPolyEncodeBytesCodeCtx encodeBytesPhysCost encodeBytesSlotsCost
  polyEncodeBytesVal encodeBytes_eq_ok polyEncoderEncodeBytesSpec spqr_poly_encoder_encode_bytes_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx PolyEncoderNextChunkMaxOk
  polyNextChunkVal nextChunkPhysCost nextChunkSlotsCost nextChunkStackNeed polyEncoderNextChunkSpec)
open LibsignalBinary.Proofs.Spqr.PolyNextChunk (PolyEncoderNextChunkBound polyEncoderNextChunkTag64Spec
  spqr_poly_encoder_next_chunk_sym_ok spqr_poly_encoder_next_chunk_chunked_ok spqr_poly_encoder_next_chunk_tag64_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (polyAddChunkVal_fields)
open LibsignalBinary.Proofs.Spqr.PolyAddChunk (SpqrPolyAddChunkPlacement SpqrPolyAddChunkCodeCtx addChunkBucketPhysCost addChunkBucketSlotsCost
  polyAddChunkVal addChunk_eq_ok polyAddChunkVal_wf polyDecoderAddChunkSpec spqr_poly_decoder_add_chunk_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement SpqrPolyDecodedMsgCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsg (polyDecoderDecodedMsgReadySpec polyDecoderDecodedMsgOnceInvSpec
  spqr_poly_decoder_decoded_msg_ready_sym_ok spqr_poly_decoder_decoded_msg_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodec (SpqrPolyCodecPlacement SpqrPolyCodecCodeCtx SpqrPolyFromPbCodeCtx polyEncoderIntoPbSpec polyDecoderIntoPbSpec
  polyEncoderFromPbTag64Spec polyEncoderFromPbSpec polyDecoderFromPbSpec poly_encoder_into_pb_ok poly_decoder_into_pb_ok
  poly_encoder_from_pb_tag64_ok poly_encoder_from_pb_ok poly_decoder_from_pb_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (polyEncoderEncodeBytesCallSpec polyDecoderAddChunkCallSpec)
open LibsignalBinary.Generated.Spqr (cst8_off28Atom cst8_off30Atom cst16_off120Atom cst16_off130Atom cst16_off140Atom cst16_off150Atom
  cst16_off160Atom cst16_off170Atom cst16_off180Atom cst16_off190Atom cst16_off1b0Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off2a0Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom)

structure PolyPlacement (pl : LinkPlacement) : Prop where
  encode_bytes : SpqrPolyEncodeBytesPlacement pl := by exact {}
  next_chunk : SpqrPolyNextChunkPlacement pl := by exact {}
  add_chunk : SpqrPolyAddChunkPlacement pl := by exact {}
  decoded_msg : SpqrPolyDecodedMsgPlacement pl := by exact {}
  codec : SpqrPolyCodecPlacement pl := by exact {}

@[expose] def PolyLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyEncoderEncodeBytesAtom pl ∗ CodeAtomLoaded polyEncoderNextChunkAtom pl ∗ CodeAtomLoaded polyDecoderAddChunkAtom pl ∗
  CodeAtomLoaded polyDecoderDecodedMsgAtom pl ∗ CodeAtomLoaded polyEncoderIntoPbAtom pl ∗ CodeAtomLoaded polyDecoderIntoPbAtom pl ∗
  CodeAtomLoaded polyEncoderFromPbAtom pl ∗ CodeAtomLoaded polyDecoderFromPbAtom pl ∗ CodeAtomLoaded polyComputeAtAtom pl ∗
  CodeAtomLoaded polyLagrangePrepAtom pl ∗ CodeAtomLoaded polyLagrangeCompAtom pl ∗ SpqrDropCodeCtx pl ∗ SpqrRawVecCodeCtx pl ∗ Gf16CodeCtx pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗ RODataAtomLoaded cst8_off30Atom pl ∗ RODataAtomLoaded cst16_off120Atom pl ∗ RODataAtomLoaded cst16_off130Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl ∗ RODataAtomLoaded cst16_off150Atom pl ∗ RODataAtomLoaded cst16_off160Atom pl ∗ RODataAtomLoaded cst16_off170Atom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗ RODataAtomLoaded cst16_off190Atom pl ∗ RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off240Atom pl ∗
  RODataAtomLoaded cst16_off250Atom pl ∗ RODataAtomLoaded cst16_off260Atom pl ∗ RODataAtomLoaded cst16_off270Atom pl ∗ RODataAtomLoaded cst16_off2a0Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom pl ∗ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom pl
instance instSepPersistentPolyLoadedCtx (pl : LinkPlacement) : SepPersistent (PolyLoadedCtx pl) := by unfold PolyLoadedCtx; infer_instance
private theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)
theorem PolyLoadedCtx.toEncodeBytes {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyEncodeBytesCodeCtx pl := by unfold PolyLoadedCtx SpqrPolyEncodeBytesCodeCtx; sep_cancel
theorem PolyLoadedCtx.toDrop {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrDropCodeCtx pl := by unfold PolyLoadedCtx; sep_cancel
theorem PolyLoadedCtx.toRawVec {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrRawVecCodeCtx pl := by unfold PolyLoadedCtx; sep_cancel
theorem PolyLoadedCtx.toEval {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyEvalCodeCtx pl := by unfold PolyLoadedCtx SpqrPolyEvalCodeCtx; sep_cancel
theorem PolyLoadedCtx.toInterp {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyInterpCodeCtx pl := by unfold PolyLoadedCtx SpqrPolyInterpCodeCtx; sep_cancel
theorem PolyLoadedCtx.toAddChunk {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyAddChunkCodeCtx pl := by unfold PolyLoadedCtx SpqrPolyAddChunkCodeCtx; sep_cancel
theorem PolyLoadedCtx.toCodec {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyCodecCodeCtx pl := by unfold PolyLoadedCtx SpqrPolyCodecCodeCtx SpqrPolyFromPbCodeCtx; sep_cancel
theorem PolyLoadedCtx.toDecodedMsg {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyDecodedMsgCodeCtx pl :=
  pers_pair (by unfold PolyLoadedCtx; sep_cancel) (pers_pair PolyLoadedCtx.toInterp PolyLoadedCtx.toEval)
theorem PolyLoadedCtx.toNextChunk {pl : LinkPlacement} : PolyLoadedCtx pl ⊢ SpqrPolyNextChunkCodeCtx pl :=
  have hcpu : PolyLoadedCtx pl ⊢ SpqrCpuCodeCtx pl := Entails.trans (by unfold PolyLoadedCtx; sep_cancel : PolyLoadedCtx pl ⊢ Gf16CodeCtx pl) (by unfold Gf16CodeCtx; sep_cancel)
  pers_pair (by unfold PolyLoadedCtx; sep_cancel) (pers_pair PolyLoadedCtx.toEval (pers_pair PolyLoadedCtx.toInterp
    (pers_pair PolyLoadedCtx.toDrop (pers_pair hcpu (by unfold PolyLoadedCtx; sep_cancel)))))
private theorem polyDecoderOwn_len16 {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dec : PolyDecoder} :
    PolyDecoderOwn block ptr .full dec ⊢ ⌜dec.pts.length = 16⌝ ∗ PolyDecoderOwn block ptr .full dec := by
  unfold PolyDecoderOwn; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h.2.1 (by refine Entails.trans ?_ (sepExists_intro _ pad); exact pure_sepConj_intro_left h Entails.rfl)
section Contracts
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
theorem spqr_poly_encode_bytes_ok (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx (polyEncoderEncodeBytesSpec m.Heap m.Block sretPtr msgPtr dqMsg msg pa sa aSN) :=
  spqr_poly_encoder_encode_bytes_sym_ok m sretPtr msgPtr dqMsg msg pa sa aSN dSN rSN hpl.encode_bytes (Entails.trans hctx PolyLoadedCtx.toEncodeBytes) hdeps
theorem spqr_poly_encode_bytes_call_ok (m : MallocngIface onExit pl) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa pn sln sn aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hp : encodeBytesPhysCost msg.length ≤ pn)
    (hs : encodeBytesSlotsCost msg.length ≤ sln) (hsn : 0x230 + aSN ≤ sn) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa pn sln sn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyEncoderEncodeBytesCallSpec]
  refine Reaches.assert_pure
    (φ := rb0.x8 = sretPtr ∧ rb0.x0 = msgPtr ∧ rb0.x1 = BitVec.ofNat 64 msg.length ∧ PolyEncoder.encodeBytes msg = .ok res ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa)
    (by sep_cancel) fun ⟨hx8, hx0, hx1, hres, _, hsret, hmlt, hmbnd, hpa, hsa⟩ => ?_
  have hres_eq : res = polyEncodeBytesVal msg := by rw [encodeBytes_eq_ok msg] at hres; exact (Except.ok.inj hres).symm
  subst hres_eq
  have hpre : (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg (polyEncodeBytesVal msg) pa sa pn sln sn).pre rb0 ⊢
      (polyEncoderEncodeBytesSpec m.Heap m.Block sretPtr msgPtr dqMsg msg pa sa aSN).pre rb0 := by
    dsimp only [polyEncoderEncodeBytesCallSpec, polyEncoderEncodeBytesSpec]
    exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hx8, hx0, hx1, hsret, hmlt, hmbnd, by omega, by omega⟩ Entails.rfl
  have hpost : ∀ rb1, (polyEncoderEncodeBytesSpec m.Heap m.Block sretPtr msgPtr dqMsg msg pa sa aSN).post rb0 rb1 ⊢
      (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg (polyEncodeBytesVal msg) pa sa pn sln sn).post rb0 rb1 := fun _ => by
    dsimp only [polyEncoderEncodeBytesSpec, polyEncoderEncodeBytesCallSpec]
    refine Entails.trans ?_ (sepExists_intro _ (pa - encodeBytesPhysCost msg.length))
    refine Entails.trans ?_ (sepExists_intro _ (sa - encodeBytesSlotsCost msg.length))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  exact Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb1 => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb1)))))
    (spqr_poly_encode_bytes_ok m sretPtr msgPtr dqMsg msg pa sa aSN dSN rSN hpl hctx hdeps rb0 sn hsp0 hsn)

theorem spqr_poly_next_chunk_ok (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv) (hbnd : PolyEncoderNextChunkBound enc pa) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx (polyEncoderNextChunkSpec m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv) :=
  spqr_poly_encoder_next_chunk_sym_ok m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv hpl.next_chunk (Entails.trans hctx PolyLoadedCtx.toNextChunk) hdeps hcpu hbnd
theorem spqr_poly_next_chunk_chunked_ok (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp) (hpl : PolyPlacement pl)
    (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block selfPtr sretPtr enc (polyNextChunkVal enc).1 (polyNextChunkVal enc).2
        (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc pa ∧ nextChunkPhysCost enc ≤ pa ∧ nextChunkSlotsCost enc ≤ sa⌝ ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwInv ∗ m.Heap pa sa)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwInv ∗ m.Heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) (nextChunkStackNeed aSN dSN rSN hwSN)) :=
  spqr_poly_encoder_next_chunk_chunked_ok m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv hpl.next_chunk (Entails.trans hctx PolyLoadedCtx.toNextChunk) hdeps hcpu
theorem spqr_poly_next_chunk_tag64_ok (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp) (hpl : PolyPlacement pl)
    (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx (polyEncoderNextChunkTag64Spec m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv) :=
  spqr_poly_encoder_next_chunk_tag64_sym_ok m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv hpl.next_chunk (Entails.trans hctx PolyLoadedCtx.toNextChunk) hdeps hcpu

theorem spqr_poly_add_chunk_ok (m : MallocngIface onExit pl) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk)
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx (polyDecoderAddChunkSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec chunk pa sa aSN rSN) :=
  spqr_poly_decoder_add_chunk_sym_ok m selfPtr chunkPtr dqChunk dec chunk pa sa aSN dSN rSN hpl.add_chunk (Entails.trans hctx PolyLoadedCtx.toAddChunk) hdeps

theorem spqr_poly_add_chunk_call_ok (m : MallocngIface onExit pl) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder)
    (chunk : Chunk) (pa sa pn sln sn aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hp : 16 * addChunkBucketPhysCost ≤ pn)
    (hs : 16 * addChunkBucketSlotsCost ≤ sln) (hsn : 0x60 + (112 + Nat.max aSN rSN) ≤ sn) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec dec' chunk pa sa pn sln sn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyDecoderAddChunkCallSpec]
  refine Reaches.assert_pure
    (φ := rb0.x0 = selfPtr ∧ rb0.x1 = chunkPtr ∧ dec.addChunk chunk = .ok dec' ∧ PolyDecoderWf dec ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa)
    (by sep_cancel) fun ⟨hx0, hx1, hdec', hwf, _, _, _, hpa, hsa⟩ => ?_
  refine Reaches.assert_pure (φ := dec.pts.length = 16) (by sep_rw [polyDecoderOwn_len16]; sep_cancel) fun h16 => ?_
  have hdec_eq : dec' = polyAddChunkVal dec chunk := by rw [addChunk_eq_ok dec chunk h16] at hdec'; exact (Except.ok.inj hdec').symm
  have hpre : (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec dec' chunk pa sa pn sln sn).pre rb0 ⊢
      (polyDecoderAddChunkSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec chunk pa sa aSN rSN).pre rb0 := by
    dsimp only [polyDecoderAddChunkCallSpec, polyDecoderAddChunkSpec]
    exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hx0, hx1, hwf, by omega, by omega⟩ Entails.rfl
  have hpost : ∀ rb1, (polyDecoderAddChunkSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec chunk pa sa aSN rSN).post rb0 rb1 ⊢
      (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec dec' chunk pa sa pn sln sn).post rb0 rb1 := fun _ => by
    dsimp only [polyDecoderAddChunkSpec, polyDecoderAddChunkCallSpec]; rw [← hdec_eq]
    refine Entails.trans ?_ (sepExists_intro _ (pa - 16 * addChunkBucketPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - 16 * addChunkBucketSlotsCost))
    exact pure_sepConj_intro_left ⟨by omega, by omega, hdec_eq ▸ polyAddChunkVal_wf chunk hwf,
      hdec_eq ▸ (polyAddChunkVal_fields dec chunk h16).2.1⟩ Entails.rfl
  exact Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb1 => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb1)))))
    (spqr_poly_add_chunk_ok m selfPtr chunkPtr dqChunk dec chunk pa sa aSN dSN rSN hpl hctx hdeps rb0 sn hsp0 hsn)

theorem spqr_poly_decoded_msg_ready_ok (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx (polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg pa sa aSN dSN rSN) :=
  spqr_poly_decoder_decoded_msg_ready_sym_ok m selfPtr sretPtr dqDec dec optMsg pa sa aSN dSN rSN hpl.decoded_msg (Entails.trans hctx PolyLoadedCtx.toDecodedMsg) hdeps
theorem spqr_poly_decoded_msg_ok (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa aSN dSN rSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwSN : Nat) (hwInv : SepProp)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwSN hwInv hwInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx (polyDecoderDecodedMsgOnceInvSpec m selfPtr sretPtr dqDec dec optMsg pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv) :=
  spqr_poly_decoder_decoded_msg_sym_ok m selfPtr sretPtr dqDec dec optMsg pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv hpl.decoded_msg (Entails.trans hctx PolyLoadedCtx.toDecodedMsg) hdeps hcpu

theorem spqr_poly_encoder_into_pb_ok (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64) (enc : PolyEncoder) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx (polyEncoderIntoPbSpec m outPtr selfPtr enc pa sa aSN dSN) :=
  poly_encoder_into_pb_ok m outPtr selfPtr enc pa sa aSN dSN rSN hpl.codec (Entails.trans hctx PolyLoadedCtx.toCodec) hdeps
theorem spqr_poly_decoder_into_pb_ok (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64) (dec : PolyDecoder) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx (polyDecoderIntoPbSpec m outPtr selfPtr dec pa sa aSN dSN) :=
  poly_decoder_into_pb_ok m outPtr selfPtr dec pa sa aSN dSN rSN hpl.codec (Entails.trans hctx PolyLoadedCtx.toCodec) hdeps
theorem spqr_poly_encoder_from_pb_tag64_ok (m : MallocngIface onExit pl) (sretPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder) (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx (polyEncoderFromPbTag64Spec m.Heap m.Block sretPtr pbPtr pb res pa sa aSN dSN) :=
  poly_encoder_from_pb_tag64_ok m sretPtr pbPtr pb res pa sa aSN dSN rSN hpl.codec (Entails.trans hctx PolyLoadedCtx.toCodec) hdeps
theorem spqr_poly_encoder_from_pb_ok (m : MallocngIface onExit pl) (sretPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder) (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx (polyEncoderFromPbSpec m.Heap m.Block sretPtr pbPtr pb res pa sa aSN dSN) :=
  poly_encoder_from_pb_ok m sretPtr pbPtr pb res pa sa aSN dSN rSN hpl.codec (Entails.trans hctx PolyLoadedCtx.toCodec) hdeps
theorem spqr_poly_decoder_from_pb_ok (m : MallocngIface onExit pl) (sretPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx (polyDecoderFromPbSpec m.Heap m.Block sretPtr pbPtr pb res pa sa aSN dSN) :=
  poly_decoder_from_pb_ok m sretPtr pbPtr pb res pa sa aSN dSN rSN hpl.codec (Entails.trans hctx PolyLoadedCtx.toCodec) hdeps

theorem spqr_grow_one_gf16_fresh_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOneGf16Sym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 2 pa sa aSN) :=
  hdeps.grow_one_gf16_fresh_ok hpl.add_chunk.rawVec (Entails.trans hctx PolyLoadedCtx.toRawVec) selfPtr oldPtr pa sa
theorem spqr_grow_one_gf16_grow_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOneGf16Sym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 2 oldCap bs pa sa rSN) :=
  hdeps.grow_one_gf16_grow_ok hpl.add_chunk.rawVec (Entails.trans hctx PolyLoadedCtx.toRawVec) selfPtr oldPtr oldCap bs pa sa
theorem spqr_grow_one_pt_fresh_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePtSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 4 pa sa aSN) :=
  hdeps.grow_one_pt_fresh_ok hpl.add_chunk.rawVec (Entails.trans hctx PolyLoadedCtx.toRawVec) selfPtr oldPtr pa sa
theorem spqr_grow_one_pt_grow_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePtSym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 4 oldCap bs pa sa rSN) :=
  hdeps.grow_one_pt_grow_ok hpl.add_chunk.rawVec (Entails.trans hctx PolyLoadedCtx.toRawVec) selfPtr oldPtr oldCap bs pa sa
theorem spqr_grow_one_ptslice_fresh_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePtSliceSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 16 pa sa aSN) :=
  let hr := Entails.trans hctx PolyLoadedCtx.toRawVec; grow_one_ptslice_fresh_sym_ok m selfPtr oldPtr pa sa aSN hpl.add_chunk.rawVec.sym_grow_ptslice
    (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel)) (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.add_chunk.rawVec.ven_grow_ptslice_fg hpl.add_chunk.rawVec.ven_fg_shim hpl.add_chunk.rawVec.ven_fg_alloc hdeps.shim_ok (hdeps.alloc_ok pa sa)
theorem spqr_grow_one_ptslice_grow_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePtSliceSym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 16 oldCap bs pa sa rSN) :=
  let hr := Entails.trans hctx PolyLoadedCtx.toRawVec; grow_one_ptslice_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa rSN hpl.add_chunk.rawVec.sym_grow_ptslice
    (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel)) (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.add_chunk.rawVec.ven_grow_ptslice_fg hpl.add_chunk.rawVec.ven_fg_realloc (fun oldReq => hdeps.realloc_ok oldPtr bs oldReq pa sa)
theorem spqr_grow_one_poly_fresh_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (pa sa aSN dSN rSN : Nat)
    (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePolySym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 24 pa sa aSN) :=
  let hr := Entails.trans hctx PolyLoadedCtx.toRawVec; grow_one_poly_fresh_sym_ok m selfPtr oldPtr pa sa aSN hpl.add_chunk.rawVec.sym_grow_poly
    (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel)) (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.add_chunk.rawVec.ven_grow_poly_fg hpl.add_chunk.rawVec.ven_fg_shim hpl.add_chunk.rawVec.ven_fg_alloc hdeps.shim_ok (hdeps.alloc_ok pa sa)
theorem spqr_grow_one_poly_grow_ok (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.symAddr spqrGrowOnePolySym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 24 oldCap bs pa sa rSN) :=
  let hr := Entails.trans hctx PolyLoadedCtx.toRawVec; grow_one_poly_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa rSN hpl.add_chunk.rawVec.sym_grow_poly
    (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel)) (Entails.trans hr (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.add_chunk.rawVec.ven_grow_poly_fg hpl.add_chunk.rawVec.ven_fg_realloc (fun oldReq => hdeps.realloc_ok oldPtr bs oldReq pa sa)

theorem poly_drop_poly16_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64) (bss : List (List (BitVec 8)))
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx (dropGlueFlat16Spec m 2 basePtr bss pa sa dSN) :=
  drop_glue_poly16_atom_ok m basePtr bss pa sa dSN hpl.next_chunk.drop (Entails.trans (Entails.trans hctx PolyLoadedCtx.toDrop) (by unfold SpqrDropCodeCtx; sep_cancel)) hdeps.dealloc_ok
theorem poly_drop_poly_encoder_ok (m : MallocngIface onExit pl) (encPtr : BitVec 64) (enc : PolyEncoder)
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx (dropGluePolyEncoderSpec m encPtr enc pa sa dSN) :=
  drop_glue_poly_encoder_atom_ok m encPtr enc pa sa dSN hpl.next_chunk.drop (Entails.trans hctx PolyLoadedCtx.toDrop) hdeps.dealloc_ok
theorem poly_drop_proto_poly_encoder_ok (m : MallocngIface onExit pl) (pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx (dropGlueProtoPolyEncoderSpec m pbPtr pb pa sa dSN) :=
  drop_glue_proto_poly_encoder_atom_ok m pbPtr pb pa sa dSN hpl.next_chunk.drop (Entails.trans (Entails.trans hctx PolyLoadedCtx.toDrop) (by unfold SpqrDropCodeCtx; sep_cancel)) hdeps.dealloc_ok
theorem poly_drop_sorted_set16_ok (m : MallocngIface onExit pl) (basePtr : BitVec 64) (sets : List SortedSetPt)
    (pa sa aSN dSN rSN : Nat) (hpl : PolyPlacement pl) (hctx : ctx ⊢ PolyLoadedCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aSN dSN rSN) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      { stackNeed := 32 + dSN, pre := fun rb => ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗ SortedSetSliceOwn m.Block basePtr .full sets ∗ m.Heap pa sa
        post := fun _ _ => ptsToUninit basePtr 384 ∗ m.Heap pa sa } :=
  drop_glue_sorted_set16_atom_ok m basePtr sets pa sa dSN hpl.next_chunk.drop (Entails.trans (Entails.trans hctx PolyLoadedCtx.toDrop) (by unfold SpqrDropCodeCtx; sep_cancel)) hdeps.dealloc_ok

end Contracts
end LibsignalBinary.Proofs.Spqr.Poly
