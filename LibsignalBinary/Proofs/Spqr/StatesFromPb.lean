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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
import LibsignalBinary.Proofs.Spqr.StatesFromPbPrologue
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm0
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm10

/-!
# SPQR v1.6.0 `States::from_pb` Top-Level `AbiCallOk` Contracts (**EXPORT 30**, `StatesFromPb`)

Assembles the `none` branch and all 11 jump-table arms (`0..10`, including untagged Arm `7`
`Ct1Sampled`) of `_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`
(`spqrStatesFromPbSym`, `2,892` instructions) into `0-sorry` atom-level and symbol-level
`AbiCallOk` contracts against `statesFromPbSpec` for [SPQR](.).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPb

open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp SepPersistent Entails Reaches
  AbiCallOk regsOwn StackBelow ptsToUninit
  sepConj_elim_left sepConj_elim_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec
  rustAllocSym rdlAllocSpec
  rustDeallocSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Poly PolyEncoder PolyDecoder PolynomialError
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  V1State spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrStatesFromPbSym extMemcpySym
  PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  statesFromPbSpec
  UnchunkedCt1SentOwn UnchunkedEkSentOwn
  dropGlueSpec authFromPbCallSpec
  polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  statesFromPbAtom statesFromPbJtAtom
  authFromPbAtom polyEncoderFromPbAtom polyDecoderFromPbAtom
  dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueProtoPolyEncoderAtom
  dropGlueCt1SentAtom dropGlueEkSentAtom dropGluePbCt1SentEkRecvAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk inlineAuthPhysCost
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPrologue (
  v1StateAuthMaxOk_of_budget prologue_alloc_0000_to_002c
  prologue_none_002c prologue_jt_002c prologue_tagged_002c
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm0 (exec_arm0_keysUnsampled)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1 (exec_arm1_keysSampled)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2 (exec_arm2_headerSent)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3 (exec_arm3_ct1Received)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4 (exec_arm4_ekSentCt1Received)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5 (exec_arm5_noHeaderReceived)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6 (exec_arm6_headerReceived)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (unpack_chunkedCt1Sampled_w0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7 (exec_arm7_ct1Sampled)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8 (exec_arm8_ekReceivedCt1Sampled)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9 (exec_arm9_ct1Acknowledged)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm10 (exec_arm10_ct2Sampled)

private theorem reaches_pure_4th {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  refine Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) ?_
  exact Reaches.pure_left hk

/-- Exact-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_exact_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb)
        (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl :=
    hctx.trans (sepConj_elim_left _ _)
  have hcode_eks : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))
  have hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [statesFromPbSpec, statesFromPbStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx8, hpb_bnd, hpb_al, hsret_bnd, hsret_al, hphys, hslots⟩ => ?_
  have hmax : V1StateAuthMaxOk pb := v1StateAuthMaxOk_of_budget deps pb physAvail hphys hmax_or
  refine prologue_alloc_0000_to_002c rb0 pbPtr sretPtr (statesSubStackNeed deps) _
    hcode hsp0 hx0 hx8 fun rb2c hsp980 hcs hsp hx0_2c hx19 hx29 => ?_
  have hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail :=
    { hsp0 := hsp0
      hsp980 := hsp980
      hpb_bnd := hpb_bnd
      hpb_al := hpb_al
      hsret_bnd := hsret_bnd
      hsret_al := hsret_al
      hphys := hphys
      hslots := hslots
      hmax := hmax }
  dsimp only [V1StatePBOwn]
  rcases hpb : pb.innerState with _ | st
  · conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail216 =>
      Reaches.mono_pre
        (show _ ⊢ ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail216.length = 216⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, ht216⟩ => ?_)
    refine Reaches.mono_pre ?_
      (prologue_none_002c deps rb0 rb2c pbPtr sretPtr pb tail216 physAvail slotsAvail
        hcode hb hpb ht216 hcs hsp hx0_2c hx19)
    sep_perm
  · cases st with
    | keysUnsampled v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000000#64 0x0080#64 0x40#64
          0 160 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm0_keysUnsampled deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | keysSampled v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000001#64 0x0434#64 0xa8#64
          1 56 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm1_keysSampled deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | headerSent v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000002#64 0x01dc#64 0xb8#64
          2 40 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm2_headerSent deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | ct1Received v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000003#64 0x0294#64 0xa8#64
          3 56 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm3_ct1Received deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hcode_eks hb hrArm hpb)
    | ekSentCt1Received v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000004#64 0x00e8#64 0x98#64
          4 72 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm4_ekSentCt1Received deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hcode_eks hb hrArm hpb)
    | noHeaderReceived v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000005#64 0x0520#64 0x68#64
          5 120 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm5_noHeaderReceived deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | headerReceived v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000006#64 0x0594#64 0x80#64
          6 96 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm6_headerReceived deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | ct1Sampled v =>
      refine Reaches.mono_pre
        (by dsimp only; sep_rw [unpack_chunkedCt1Sampled_w0 m.Block pbPtr v]; exact Entails.rfl) ?_
      conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun w0 =>
        Reaches.mono_pre
          (show _ ⊢ ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ w0 ≠ ProtoPBDefs.nicheMinus2Word ∧
            11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨_, hne2, hge11⟩ => ?_)
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rb2c ∗
          StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesFromPbCommon.StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          Carbon.ptsToU64 pbPtr .full w0 ∗
          (StatesFromPbArm7a.Arm7UcTailOwn m.Block pbPtr v.uc w0 ∗
            ProtoPBDefs.OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
            ProtoPBDefs.OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk) ∗
          m.Heap physAvail slotsAvail by sep_perm) ?_
      refine prologue_jt_002c deps rb0 rb2c pbPtr sretPtr w0 0x0404#64 7 pb
        (StatesFromPbArm7a.Arm7UcTailOwn m.Block pbPtr v.uc w0 ∗
          ProtoPBDefs.OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
          ProtoPBDefs.OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk)
        physAvail slotsAvail
        hcode hro hb (by decide) hne2 (Or.inr ⟨hge11, rfl⟩) (by decide) hcs hsp hx0_2c hx19 hx29
        fun rbArm hrArm hx9 => ?_
      refine Reaches.mono_pre ?_
        (exec_arm7_ct1Sampled deps rb0 rbArm pbPtr sretPtr w0 pb v physAvail slotsAvail
          hpl hcode hcode_ct1 hb hrArm hx9 hpb)
      sep_perm
    | ekReceivedCt1Sampled v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000008#64 0x06bc#64 0xc0#64
          8 32 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm8_ekReceivedCt1Sampled deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)
    | ct1Acknowledged v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x8000000000000009#64 0x019c#64 0xb0#64
          9 48 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm9_ct1Acknowledged deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hcode_ct1 hb hrArm hpb)
    | ct2Sampled v =>
      exact Reaches.mono_pre (by dsimp only; sep_perm)
        (prologue_tagged_002c deps rb0 rb2c pbPtr sretPtr 0x800000000000000a#64 0x0638#64 0x78#64
          10 104 pb _ physAvail slotsAvail hcode hro hb (by decide) (by decide) (by decide) (by decide)
          hcs hsp hx0_2c hx19 hx29 fun rbArm hrArm =>
            exec_arm10_ct2Sampled deps rb0 rbArm pbPtr sretPtr pb v physAvail slotsAvail
              hpl hcode hb hrArm hpb)

/-- Monotone-budget `AbiCallOk` contract for `statesFromPbAtom` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_atom_ok_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
      (statesFromPbPhysNeed deps pb)
      (statesFromPbSlotsNeed deps pb)
      (statesFromPbStackNeed deps))
    hstk_le
    (fun rb => ?_)
    (fun _ _ => ?_)
    (states_from_pb_atom_ok_exact_of_deps m deps hpl pbPtr sretPtr pb
      physAvail slotsAvail hmax_or hctx)
  · dsimp only [statesFromPbSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hx8, hb0, ha0, hb8, ha8, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hx8, hb0, ha0, hb8, ha8, Nat.le_trans hphys_le hp, Nat.le_trans hslots_le hs⟩
        Entails.rfl
  · dsimp only [statesFromPbSpec]
    refine sepExists_elim fun pa => Entails.trans ?_ (sepExists_intro _ pa)
    refine sepExists_elim fun sa => Entails.trans ?_ (sepExists_intro _ sa)
    exact pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
      pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Symbol-level `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym` given `SpqrStatesFromPbDeps`. -/
theorem states_from_pb_sym_ok_of_deps {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hpl.sym_states_from_pb]
  exact states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hmax_or hphys_le hslots_le hstk_le hctx

/-- Unbundled atom-level `AbiCallOk` contract for `States::from_pb` (`statesFromPbAtom`). -/
theorem states_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_atom_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hmax_or hphys_le hslots_le hstk_le hctx

/-- Symbol-level `@[fn_spec]` `AbiCallOk` contract for **EXPORT 30** `spqrStatesFromPbSym`
(`_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb`). -/
@[fn_spec "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb"]
theorem states_from_pb_sym_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hmax_or hphys_le hslots_le hstk_le hctx

/-- Alias of `states_from_pb_sym_ok` matching the `spqr_*_sym_ok` top-level export convention. -/
theorem spqr_states_from_pb_sym_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64)
    (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_le : statesFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_le : statesFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstk_le : statesFromPbStackNeed deps ≤ stackNeed := by omega)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  states_from_pb_sym_ok_of_deps m deps hpl pbPtr sretPtr pb
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hmax_or hphys_le hslots_le hstk_le hctx

end LibsignalBinary.Proofs.Spqr.StatesFromPb
