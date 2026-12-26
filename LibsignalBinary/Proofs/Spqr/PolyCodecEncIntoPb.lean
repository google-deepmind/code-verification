/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PolyEncIntoPbDecomp

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract for `spqr::encoding::polynomial::PolyEncoder::into_pb`
(`polyEncoderIntoPbAtom`) via ProofLib V5 (`ProofLib.Arm64.V5` / `MidProg` `wpProgCall`) over
`GeneratedLean.VDec.SpqrV5PolyEncIntoPbDecomp`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left bupd_mono bupd_sepConj bupd_intro
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  gf16ListLeBytes gf16ListLeBytes_length PolyEncoderOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom dropGluePoly16Atom gf16ListLeBytes_nil gf16ListLeBytes_cons
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  pair_u32_pad4_to_uninit8 dealloc_noRefund_of_mallocng
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_poly16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  leBytes128_pair64 out_q0_split leBytes64_u32_pad4 bv_lsl1_eq bv_lsl1_toNat slot_off24_next
  outer_split24 outer_slot_bnd24 k_succ_eq flatMap_u16ToBeBytes_length
  fold_out_byteVec_empty_gen fold_out_byteVec_nonempty_gen
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement Gf16VecSliceOwn gf16SerializeBe
  polySliceOwn_eq_gf16VecSliceOwn pointSliceOwn_eq_gf16VecSliceOwn
  flatVecSliceOwn_eq_gf16VecSliceOwn
)
open LibsignalBinary.Generated.Spqr (cst16_off190Atom)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.SpqrV5PolyEncIntoPbDecomp (
  spqrPolyEncIntoPb_cc spqrPolyEncIntoPb_ccTable spqrPolyEncIntoPb_hints spqrPolyEncIntoPb_l1
)

public section

export LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement
)

/-! ## 1. Top-Level `PolyEncoder::into_pb` Contract (`polyEncoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ maxReq) ∧
      2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc) ≤ physAvail ∧
      2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn Block selfPtr .full enc ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
      (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))

/-- AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ MAX_MALLOC_REQ) ∧
      2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc) ≤ physAvail ∧
      2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn m.Block selfPtr .full enc ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc)))
      (slotsAvail - (2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc)))

#derive_abi_frames polyEncoderIntoPbSpec

end

private abbrev markDeadHints : Nat → List Arm64AtomBlockHint → List Arm64AtomBlockHint
  | _, [] => []
  | i, bh :: rest =>
    (match i with
      | 11 | 15 | 24 | 27 | 29 => { bh with dead := true }
      | _ => bh) :: markDeadHints (i + 1) rest

private abbrev markDeadBlocks : Nat → List V4Block → List V4Block
  | _, [] => []
  | i, blk :: rest =>
    (match i with
      | 11 | 15 | 24 | 27 | 29 => { blk with ops := [], term := .unreachable }
      | _ => blk) :: markDeadBlocks (i + 1) rest

private def encHintsLive : Arm64AtomHints :=
  { spqrPolyEncIntoPb_hints with blocks := markDeadHints 0 spqrPolyEncIntoPb_hints.blocks }

private def encFnLiveL1 : V4Fn :=
  { spqrPolyEncIntoPb_l1 with blocks := markDeadBlocks 0 spqrPolyEncIntoPb_l1.blocks }

private theorem encHintsLive_relocs_covered (pl : LinkPlacement) (hpl : EncIntoPbPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded polyEncoderIntoPbAtom encHintsLive pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hcheck : ∀ r ∈ polyEncoderIntoPbAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      (∃ b ∈ encHintsLive.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
      r.offset ∈ [44, 56, 68, 80, 216, 228, 476, 488, 652] := by
    decide
  exact hpl.ven_enc_into_pb r.offset (hcheck r hr hkind hlive)

private theorem encFnLive_atom_ok :
    checkArm64Atom polyEncoderIntoPbAtom spqrPolyEncIntoPb_ccTable encHintsLive encFnLiveL1 = true := by
  decide +kernel

private theorem encFnLive_no_tls : fnUsesTlsBase encFnLiveL1 = false := by
  decide

/-! ## 2. V5 Program, External Environment, & Linking -/

private def encSym : SymId := 7

private def encSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.atomAddr cst16_off190Atom.id
  | 3 => pl.atomAddr LibsignalBinary.Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId
  | 4 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std"
  | 5 => pl.atomAddr dropGluePoly16Atom.id
  | 6 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 7 => pl.atomAddr polyEncoderIntoPbAtom.id
  | _ => 0#64

private def encStackOf (allocSN deallocSN : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocSN
  | 5 => 32 + deallocSN
  | 7 => 224 + max allocSN (32 + deallocSN)
  | _ => 0

private structure EncEnv where
  onExit : ProcessOutcome → Prop
  pl : LinkPlacement
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  maxReq : Nat
  allocPhys : Nat → Nat
  allocSlots : Nat → Nat

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (e : EncEnv) (phys slots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => match xs with
      | [sz, align] =>
        ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ e.maxReq ∧ align.toNat ≤ 16 ∧ align.toNat ≤ sz.toNat ∧
          e.allocPhys sz.toNat ≤ phys ∧ e.allocSlots sz.toNat ≤ slots⌝ ∗ e.Heap phys slots
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sz.toNat ∗ e.Block ptr sz.toNat ∗
        e.Heap (phys - e.allocPhys sz.toNat) (slots - e.allocSlots sz.toNat)
      | _, _ => ⌜False⌝)

private def dropPoly16V4Spec (e : EncEnv) (bp : BitVec 64)
    (bss : List (List (BitVec 8))) (phys slots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun xs => match xs with
      | [a0] =>
        ⌜a0 = bp ∧ bp.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        LibsignalBinary.Proofs.Spqr.PolyDropBase.FlatVecSliceOwn e.Block 2 2 bp bss ∗ e.Heap phys slots
      | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit bp 384 ∗ e.Heap phys slots)

private def encExt (e : EncEnv) : Arm64EnvCtx where
  symAddr := encSymAddr e.pl
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = shimV4Spec) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ phys slots, spec = allocV4Spec e phys slots) ∨
    (sym = 5 ∧ cc = 4 ∧ ∃ bp bss phys slots, spec = dropPoly16V4Spec e bp bss phys slots)
  callsInd := fun _ _ _ => False
  callConvs := spqrPolyEncIntoPb_ccTable

private def encProg : MidProg :=
  MidProg.add MidProg.empty encSym
    { fn := encFnLiveL1, cc := 0,
      abPred := FrameChunksAbLayout encHintsLive.frameSize encHintsLive.chunks }

private theorem encExt_shim (e : EncEnv) : (encExt e).calls 0 1 shimV4Spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem encExt_alloc (e : EncEnv) (phys slots : Nat) :
    (encExt e).calls 1 2 (allocV4Spec e phys slots) :=
  Or.inr (Or.inl ⟨rfl, rfl, phys, slots, rfl⟩)

private theorem encExtSound (e : EncEnv) {ctx : SepProp} [SepPersistent ctx]
    (allocSN deallocSN : Nat) (hpl : EncIntoPbPlacement e.pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom e.pl)
    (hshim_ok : AbiCallOk e.onExit (e.pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk e.onExit (e.pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec e.Heap e.Block e.maxReq e.allocPhys e.allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk e.onExit (e.pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec e.Heap e.Block ptr req phys slots deallocSN)) :
    Arm64ExtSound e.onExit ctx (encExt e) (encStackOf allocSN deallocSN) .sysv := by
  intro sym ccId cc sig spec hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, phys, slots, rfl⟩ | ⟨rfl, rfl, bp, bss, phys, slots, rfl⟩
  · have hcc1 : spqrPolyEncIntoPb_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide
    have hccEq : cc = aapcs64CallConv 0 0 0 0 false := Option.some.inj (hcc.symm.trans hcc1)
    subst hccEq; have hsigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj (hsig.symm.trans rfl); subst hsigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 0) (nRets := 0) (Nat.le_refl 0)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim_ok
  · have hcc2 : spqrPolyEncIntoPb_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
    have hccEq : cc = aapcs64CallConv 2 1 0 0 false := Option.some.inj (hcc.symm.trans hcc2)
    subst hccEq; have hsigEq : sig = CallSig.c 2 1 allocSN .sysv := Option.some.inj (hsig.symm.trans rfl); subst hsigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (Nat.le_refl allocSN) (fun _ => Entails.rfl)
      (fun rb rb' => by
        dsimp only [unifiedRdlAllocSpec, aapcs64GprVals]
        exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
      (halloc_ok phys slots)
  · have hcc4 : spqrPolyEncIntoPb_ccTable.lookup 4 = some (aapcs64CallConv 1 0 0 0 false) := by decide
    have hccEq : cc = aapcs64CallConv 1 0 0 0 false := Option.some.inj (hcc.symm.trans hcc4)
    subst hccEq; have hsigEq : sig = CallSig.c 1 0 (32 + deallocSN) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hsigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 0) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (drop_glue_poly16_unified_atom_ok e.Heap e.Block bp bss phys slots deallocSN hpl.toSpqrDropPlacement hcode_drop hdealloc_ok)

private theorem encLinked (e : EncEnv) {ctx : SepProp} [hPers : SepPersistent ctx]
    (allocSN deallocSN : Nat) (hpl : EncIntoPbPlacement e.pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom e.pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom e.pl)
    (hshim_ok : AbiCallOk e.onExit (e.pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk e.onExit (e.pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec e.Heap e.Block e.maxReq e.allocPhys e.allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk e.onExit (e.pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec e.Heap e.Block ptr req phys slots deallocSN)) :
    Arm64ProgLinked e.onExit ctx encProg (encExt e) (encStackOf allocSN deallocSN) .sysv := by
  have hExt := encExtSound e allocSN deallocSN hpl hcode_drop hshim_ok halloc_ok hdealloc_ok
  refine arm64ProgLinked_add (cc := spqrPolyEncIntoPb_cc) (arm64ProgLinked_empty hExt) rfl
    fun envCtx hSym hInd hCc hEnv => ?_
  have hVen : ctx ⊢ AtomLiveVeneersLoaded polyEncoderIntoPbAtom encHintsLive e.pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (encHintsLive_relocs_covered e.pl hpl)
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    e.onExit polyEncoderIntoPbAtom e.pl ctx spqrPolyEncIntoPb_ccTable spqrPolyEncIntoPb_cc
    encHintsLive encFnLiveL1 envCtx (max allocSN (32 + deallocSN))
    (fun d => encStackOf allocSN deallocSN d.sym)
    rfl (fun _ h => h) encFnLive_no_tls hcode hVen encFnLive_atom_ok
    (hStackLe := fun d hd => by
      simp only [encHintsLive, spqrPolyEncIntoPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [encStackOf] <;> omega)
    (hCalls := fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [encHintsLive, spqrPolyEncIntoPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        refine ⟨rfl, ?_⟩
        have hFn := hEnv _ _ calleeCc sig spec hcc hsig hcall
        dsimp only [encExt, encSymAddr, rustNoAllocShimSym, rustAllocSym, dropGluePoly16Atom,
          AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase] at hFn ⊢
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hFn ⊢
        exact hFn)
    (hDataRefs := fun desc hmem => by
      simp only [encHintsLive, spqrPolyEncIntoPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; rw [hSym]
      simp [encExt, encSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, cst16_off190Atom])

/-! ## 3. Pure, Spatial, & External-Call Helpers -/

private theorem gf16_off_add2 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 2) + 2#64 = base + BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [BitVec.add_assoc, show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem leBytes16_rev16_v5 (g : GF16) :
    let w : BitVec 32 := BitVec.truncate 32 (BitVec.zeroExtend 64 g.value)
    let r : BitVec 32 := ((w &&& 16711935#32) <<< 8#32) ||| ((w >>> 8#32) &&& 16711935#32)
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 r)) =
      CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value := by
  dsimp only [leBytes16, CryptoVerification.LibsignalSpqrV1.u16ToBeBytes]
  congr 1
  · bv_solve
  · congr 1; bv_solve

private theorem pack_byte_vec_nil (Block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (1#64 ++ 0#64)) ∗ ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn Block hdrPtr .full [] := by
  rw [out_q0_split]; exact Entails.trans (by sep_perm) (fold_out_byteVec_empty_gen Block hdrPtr hbnd)

private theorem pack_gf16_be_pos (Block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (g0 : GF16) (rest0 : List GF16)
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : (g0 :: rest0).length * 2 < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + (g0 :: rest0).length * 2 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 ((g0 :: rest0).length * 2))) ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 ((g0 :: rest0).length * 2)) ∗
      ptsTo bufPtr .full (gf16SerializeBe (g0 :: rest0)) ∗ Block bufPtr ((g0 :: rest0).length * 2)) ⊢
      SpqrByteVecOwn Block hdrPtr .full (gf16SerializeBe (g0 :: rest0)) := by
  have hfl : (gf16SerializeBe (g0 :: rest0)).length = (g0 :: rest0).length * 2 :=
    flatMap_u16ToBeBytes_length (g0 :: rest0)
  rw [out_q0_split]
  exact Entails.trans (by sep_perm)
    (fold_out_byteVec_nonempty_gen Block hdrPtr bufPtr _ _ hfl hbnd (by simp) h63 hne hbuf_bnd)

private theorem fold_nested_cap16 (Block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle16 : vecs.length ≤ 16)
    (hne : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbnd : bufPtr.toNat + 384 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 16#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
      SpqrByteVecSliceOwn Block bufPtr .full vecs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((16 - vecs.length) * 24) ∗
      Block bufPtr 384) ⊢
      SpqrNestedByteVecOwn Block hdrPtr .full vecs := by
  unfold SpqrNestedByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 16)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show (16 : Nat) ≠ 0 by decide, ↓reduceIte, show 16 * 24 = 384 from rfl]
  exact pure_sepConj_intro_left ⟨hhdr, hle16, by decide, hne, hal8, hbnd⟩ (by sep_perm)

private theorem pair64_eq (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) = ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  rw [← leBytes128_pair64, out_q0_split]

private theorem split_uninit24 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [show ptsToUninit p 24 = ptsToUninit p (16 + 8) from rfl, ptsToUninit_add (by decide)]

private theorem bupd_ptsTo_uninit_prepend {R : SepProp} (a : BitVec 64) (bs : List (BitVec 8)) (n m : Nat)
    (hlen : bs.length = n) (hsum : n + m ≤ 2 ^ 64)
    (hR : R ⊢ |==> ptsToUninit (a + BitVec.ofNat 64 n) m) :
    (ptsTo a .full bs ∗ R) ⊢ |==> ptsToUninit a (n + m) := by
  refine Entails.trans (AtomSep.bupd_pair (ptsTo_uninit_of_full _ _) hR) (bupd_mono ?_)
  rw [hlen, ptsToUninit_add hsum]; exact Entails.rfl

private def scratch24 (a : BitVec 64) : SepProp :=
  ∃ₛ (u0 u1 u2 : BitVec 64),
    ptsToU64 a .full u0 ∗ ptsToU64 (a + 8#64) .full u1 ∗ ptsToU64 (a + 16#64) .full u2

private theorem scratch24_of_u64s (a u0 u1 u2 : BitVec 64) :
    (ptsToU64 a .full u0 ∗ ptsToU64 (a + 8#64) .full u1 ∗ ptsToU64 (a + 16#64) .full u2) ⊢ scratch24 a := by
  unfold scratch24
  refine Entails.trans ?_ (sepExists_intro _ u0)
  refine Entails.trans ?_ (sepExists_intro _ u1)
  exact sepExists_intro (fun v => ptsToU64 a .full u0 ∗ ptsToU64 (a + 8#64) .full u1 ∗ ptsToU64 (a + 16#64) .full v) u2

private theorem scratch24_elim {a : BitVec 64} {R Q : SepProp}
    (h : ∀ u0 u1 u2 : BitVec 64,
      (ptsToU64 a .full u0 ∗ ptsToU64 (a + 8#64) .full u1 ∗ ptsToU64 (a + 16#64) .full u2 ∗ R) ⊢ Q) :
    (scratch24 a ∗ R) ⊢ Q := by
  unfold scratch24
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun u0 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun u1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun u2 => ?_
  exact Entails.trans (by sep_perm) (h u0 u1 u2)

private theorem scratch24_of_pair128 (a u0 u1 u2 : BitVec 64) :
    (ptsTo a .full (leBytes128 (u1 ++ u0)) ∗ ptsToU64 (a + 16#64) .full u2) ⊢ scratch24 a := by
  rw [out_q0_split]; exact Entails.trans (by sep_perm) (scratch24_of_u64s a u0 u1 u2)

private theorem scratch24_to_uninit (a : BitVec 64) : scratch24 a ⊢ |==> ptsToUninit a 24 := by
  unfold scratch24
  refine AtomSep.sepExists_elim fun u0 => AtomSep.sepExists_elim fun u1 => AtomSep.sepExists_elim fun u2 => ?_
  have h16 : (ptsTo a .full (leBytes128 (u1 ++ u0)) ∗ ptsTo (a + 16#64) .full (leBytes64 u2)) ⊢
      |==> ptsToUninit a 24 :=
    bupd_ptsTo_uninit_prepend a (leBytes128 (u1 ++ u0)) 16 8 rfl (by decide)
      (by simpa [show BitVec.ofNat 64 16 = 16#64 from rfl] using ptsTo_uninit_of_full (a + 16#64) (leBytes64 u2))
  rw [out_q0_split] at h16; exact Entails.trans (by unfold ptsToU64; sep_perm) h16

private theorem scratch24_of_bytes (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 24) :
    ptsTo a .full bs ⊢ scratch24 a := by
  have hcat : bs = leBytes64 (word64OfBytesLE bs 0) ++
      (leBytes64 (word64OfBytesLE bs 8) ++ leBytes64 (word64OfBytesLE bs 16)) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (l := bs.drop 16) (by simp [h]),
      show bs.drop 16 = (bs.drop 8).drop 8 by simp [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [hcat, ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [show (leBytes64 (word64OfBytesLE bs 0)).length = 8 from rfl,
    show (leBytes64 (word64OfBytesLE bs 8)).length = 8 from rfl, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  exact scratch24_of_u64s a _ _ _

private theorem ptsTo_take_drop (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : n ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo a .full bs = (ptsTo a .full (bs.take n) ∗ ptsTo (a + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp [h]; omega), show (bs.take n).length = n by simp [h]]

private theorem split_pad76 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 76) :
    ptsTo (a + 0x34#64) .full bs ⊢
      ptsTo (a + 0x34#64) .full (bs.take 4) ∗
      scratch24 (a + 0x38#64) ∗ scratch24 (a + 0x50#64) ∗ scratch24 (a + 0x68#64) := by
  rw [ptsTo_take_drop _ bs 4 (by omega) (by omega),
    ptsTo_take_drop _ (bs.drop 4) 24 (by simp [h]) (by simp [h]),
    ptsTo_take_drop _ ((bs.drop 4).drop 24) 24 (by simp [h]) (by simp [h])]
  simp only [BitVec.add_assoc,
    show (0x34#64 : BitVec 64) + BitVec.ofNat 64 4 = 0x38#64 from rfl,
    show (0x38#64 : BitVec 64) + BitVec.ofNat 64 24 = 0x50#64 from rfl,
    show (0x50#64 : BitVec 64) + BitVec.ofNat 64 24 = 0x68#64 from rfl]
  refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (scratch24_of_bytes _ _ (by simp [h])))
    (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (scratch24_of_bytes _ _ (by simp [h])))
      (sepConj_mono_right _ (scratch24_of_bytes _ _ (by simp [h]))))))

private theorem gf16_src_single (p : BitVec 64) (g : GF16) :
    ptsTo p .full (gf16ListLeBytes [g]) = ptsToU16 p .full g.value := by
  rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl

private theorem gf16_src_cons (srcBuf : BitVec 64) (j : Nat) (g : GF16) (xs : List GF16)
    (h64 : (xs.length + 1) * 2 ≤ 2 ^ 64) :
    ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: xs)) =
      (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
        ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes xs)) := by
  rw [gf16ListLeBytes_cons,
    ptsTo_append (by rw [show (leBytes16 g.value).length = 2 from rfl, gf16ListLeBytes_length]; omega),
    show (leBytes16 g.value).length = 2 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]; rfl

private theorem gf16_uninit_cons (dstBuf : BitVec 64) (j n : Nat) (h64 : (n + 1) * 2 ≤ 2 ^ 64) :
    ptsToUninit (dstBuf + BitVec.ofNat 64 (j * 2)) ((n + 1) * 2) =
      (ptsToUninit (dstBuf + BitVec.ofNat 64 (j * 2)) 2 ∗
        ptsToUninit (dstBuf + BitVec.ofNat 64 ((j + 1) * 2)) (n * 2)) := by
  rw [show (n + 1) * 2 = 2 + n * 2 by omega, ptsToUninit_add (by omega),
    show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]

private theorem gf16_be_cons (dstBuf : BitVec 64) (j : Nat) (g : GF16) (xs : List GF16)
    (h64 : (xs.length + 1) * 2 ≤ 2 ^ 64) :
    (ptsTo (dstBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗
      ptsTo (dstBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16SerializeBe xs)) =
    ptsTo (dstBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: xs)) := by
  unfold gf16SerializeBe; rw [List.flatMap_cons (x := g)]
  have hl2 := flatMap_u16ToBeBytes_length xs
  rw [ptsTo_append (by rw [show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl, hl2]; omega),
    show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl,
    show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]

private theorem gf16_rev16_pts (p : BitVec 64) (g : GF16) :
    ptsTo p .full (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      ((BitVec.truncate 32 (BitVec.zeroExtend 64 g.value) &&& 16711935#32) <<< 8 |||
        BitVec.truncate 32 (BitVec.zeroExtend 64 g.value) >>> 8 &&& 16711935#32))))) =
      ptsTo p .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) := by
  dsimp only [Val.encodeLE, Val.asInt]; congr 1; exact leBytes16_rev16_v5 g

private theorem gf16_be_single (p : BitVec 64) (g : GF16) :
    ptsTo p .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) =
      ptsTo p .full (gf16SerializeBe [g]) := by
  unfold gf16SerializeBe; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem gf16_next2 (j : Nat) :
    BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem gf16_sub_cap (j m : Nat) :
    BitVec.ofNat 64 ((j + m) * 2) - BitVec.ofNat 64 (j * 2) = BitVec.ofNat 64 (m * 2) := by
  rw [show (j + m) * 2 = j * 2 + m * 2 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 2)),
    BitVec.add_sub_cancel]

private theorem gf16_flat_vec_elim {Block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {xs : List GF16} {R Q : SepProp}
    (h : ∀ (capS : Nat) (bufS : BitVec 64),
      p.toNat + 24 ≤ 2 ^ 64 → xs.length ≤ capS → capS < 2 ^ 63 → capS * 2 < 2 ^ 63 →
      bufS ≠ 0#64 → bufS.toNat % 2 = 0 → bufS.toNat + capS * 2 ≤ 2 ^ 64 →
      ((ptsToU64 p .full (BitVec.ofNat 64 capS) ∗ ptsToU64 (p + 8#64) .full bufS ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
          (if capS = 0 then emp
           else ptsTo bufS .full (gf16ListLeBytes xs) ∗
             ptsToUninit (bufS + BitVec.ofNat 64 (xs.length * 2)) ((capS - xs.length) * 2) ∗
             Block bufS (capS * 2))) ⊢ SpqrFlatVecOwn Block 2 2 p .full (gf16ListLeBytes xs)) →
      (ptsToU64 p .full (BitVec.ofNat 64 capS) ∗ ptsToU64 (p + 8#64) .full bufS ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
        (if capS = 0 then emp
         else ptsTo bufS .full (gf16ListLeBytes xs) ∗
           ptsToUninit (bufS + BitVec.ofNat 64 (xs.length * 2)) ((capS - xs.length) * 2) ∗
           Block bufS (capS * 2)) ∗ R) ⊢ Q) :
    (SpqrFlatVecOwn Block 2 2 p .full (gf16ListLeBytes xs) ∗ R) ⊢ Q := by
  unfold SpqrFlatVecOwn
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun capS => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufS => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  have hd : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hd] at h2 h3 ⊢
  refine Entails.trans (by simp only [↓reduceIte]; sep_perm) (h capS bufS h1 h3 h4 h5 h6 h7 h8 ?_)
  unfold SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ capS)
  refine Entails.trans ?_ (sepExists_intro _ bufS)
  rw [hd]
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ (by simp only [↓reduceIte]; exact Entails.rfl)

private theorem outer_loop_16_v5 (e : EncEnv)
    (baseSlicePtr bufOut : BitVec 64) (hbnd_out : bufOut.toNat + 384 ≤ 2 ^ 64)
    (Hdr : Nat → SepProp) (WpStep : Nat → SepProp) (WpDone : SepProp)
    (hOne : ∀ (xs : List GF16) (k phys slots : Nat) (R : SepProp),
      k < 16 → xs.length * 2 ≤ e.maxReq →
      (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) ≤ phys →
      (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) ≤ slots →
      ((Hdr (k + 1) ∗
          SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn e.Block (bufOut + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
          e.Heap (phys - if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2))
            (slots - if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) ∗ R) ⊢
        if k + 1 = 16 then WpDone else WpStep (k + 1)) →
      (Hdr k ∗
        SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufOut + BitVec.ofNat 64 (k * 24)) 24 ∗ e.Heap phys slots ∗ R) ⊢ WpStep k) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k phys slots : Nat) (R : SepProp),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (xs :: rest), b.length * 2 ≤ e.maxReq) →
      intoPbCostGen e.allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ phys →
      intoPbCostGen e.allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slots →
      ((Hdr 16 ∗ Gf16VecSliceOwn e.Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
        SpqrByteVecSliceOwn e.Block (bufOut + BitVec.ofNat 64 (k * 24)) .full ((xs :: rest).map gf16SerializeBe) ∗
        e.Heap (phys - intoPbCostGen e.allocPhys ((xs :: rest).map (fun b => b.length * 2)))
          (slots - intoPbCostGen e.allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗ R) ⊢ WpDone) →
      ((Hdr k ∗ Gf16VecSliceOwn e.Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
        ptsToUninit (bufOut + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
        e.Heap phys slots ∗ R) ⊢ WpStep k) := by
  intro rest; induction rest with
  | nil =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hk15 : k = 15 := by simp at hk16; omega
    subst hk15
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Gf16VecSliceOwn, AtomSep.sepConj_emp] at hcont ⊢
    refine hOne xs 15 phys slots R (by decide) (hmax xs (by simp))
      (by dsimp only [List.map, intoPbCostGen] at hphys; omega)
      (by dsimp only [List.map, intoPbCostGen] at hslots; omega) ?_
    simp only [↓reduceIte]; refine Entails.trans ?_ hcont
    simp only [List.map_cons, List.map_nil, SpqrByteVecSliceOwn, AtomSep.sepConj_emp, intoPbCostGen, Nat.add_zero]
    sep_perm
  | cons xs' rest' ih =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hsplit_out := outer_split24 hbnd_out hk16
    have hs_slice : Gf16VecSliceOwn e.Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
        (SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          Gf16VecSliceOwn e.Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      simp only [Gf16VecSliceOwn, slot_off24_next]
    have hcostP : intoPbCostGen e.allocPhys ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) +
          intoPbCostGen e.allocPhys ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    have hcostS : intoPbCostGen e.allocSlots ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) +
          intoPbCostGen e.allocSlots ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    rw [hs_slice, hsplit_out]
    refine Entails.trans (by sep_perm)
      (hOne xs k phys slots
        (Gf16VecSliceOwn e.Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
          ptsToUninit (bufOut + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ R)
        (by simp at hk16; omega) (hmax xs (by simp))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    simp only [show k + 1 ≠ 16 by simp at hk16; omega, ↓reduceIte]
    refine Entails.trans (by sep_perm)
      (ih xs' (k + 1)
        (phys - if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2))
        (slots - if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2))
        (SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn e.Block (bufOut + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗ R)
        (by simp at hk16; omega) (fun b hb => hmax b (by simp [hb]))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    refine Entails.trans ?_ hcont
    rw [hs_slice, hcostP, hcostS]
    simp only [List.map_cons, SpqrByteVecSliceOwn, slot_off24_next, Nat.sub_sub]; sep_perm

private theorem inner_gf16_loop_v5
    (hdrPtr lenPtr srcBuf innerBuf : BitVec 64) (N : Nat)
    (WpLoop : Nat → Nat → SepProp) (WpDone : SepProp)
    (hStep : ∀ (j m : Nat) (g : GF16) (R : SepProp),
      j + m + 1 = N → N * 2 < 2 ^ 63 →
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 (N * 2)) ∗
        ptsToU64 (hdrPtr + 8#64) .full innerBuf ∗
        ptsToU64 lenPtr .full (BitVec.ofNat 64 ((j + 1) * 2)) ∗
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
        ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full
          (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗ R) ⊢
        match m with | 0 => WpDone | m' + 1 => WpLoop (j + 1) (m' + 1)) →
      ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 (N * 2)) ∗
        ptsToU64 (hdrPtr + 8#64) .full innerBuf ∗
        ptsToU64 lenPtr .full (BitVec.ofNat 64 (j * 2)) ∗
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗ R) ⊢
        WpLoop j (m + 1))) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (R : SepProp),
      j + rest.length + 1 = N → N * 2 < 2 ^ 63 →
      ((ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 (N * 2)) ++ leBytes64 innerBuf) ∗
        ptsToU64 lenPtr .full (BitVec.ofNat 64 (N * 2)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
        ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗ R) ⊢ WpDone) →
      ((ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 (N * 2)) ++ leBytes64 innerBuf) ∗
        ptsToU64 lenPtr .full (BitVec.ofNat 64 (j * 2)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗ R) ⊢
        WpLoop j (rest.length + 1)) := by
  intro rest; induction rest with
  | nil =>
    intro g j R hN hlt63 hcont
    rw [gf16_src_single, ← pair64_eq]
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
    refine Entails.trans (by sep_perm) (hStep j 0 g R (by simp at hN; omega) hlt63 ?_)
    refine Entails.trans ?_ hcont
    rw [← pair64_eq, gf16_src_single, gf16_be_single, show j + 1 = N by simp at hN; omega]; sep_perm
  | cons g' rest' ih =>
    intro g j R hN hlt63 hcont
    have hsrc_split := gf16_src_cons srcBuf j g (g' :: rest') (by simp at hN ⊢; omega)
    simp only [List.length_cons]
    rw [hsrc_split, gf16_uninit_cons innerBuf j (rest'.length + 1) (by simp at hN ⊢; omega), ← pair64_eq]
    refine Entails.trans (by sep_perm)
      (hStep j (rest'.length + 1) g
        (ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest')) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2) ∗ R)
        (by simp at hN; omega) hlt63 ?_)
    refine Entails.trans ?_ (ih g' (j + 1)
      (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
        ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗ R)
      (by simp at hN; omega) hlt63 ?_)
    · rw [← pair64_eq]; sep_perm
    · refine Entails.trans ?_ hcont
      rw [hsrc_split, ← gf16_be_cons innerBuf j g (g' :: rest') (by simp at hN ⊢; omega)]; sep_perm

private theorem cond_cap_false (n : Nat) (hge : 2 ≤ n) (hlt : n < 2 ^ 64) :
    (!((1#64).ule (BitVec.ofNat 64 n) && !(BitVec.ofNat 64 n - 1#64 == 0#64))) = false := by
  have h1 : (1#64).ule (BitVec.ofNat 64 n) = true := by
    rw [BitVec.ule_eq_decide, decide_eq_true_iff]
    change 1 ≤ (BitVec.ofNat 64 n).toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have h2 : BitVec.ofNat 64 n - 1#64 ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat (by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 n) 1#64, h, BitVec.zero_add] : BitVec.ofNat 64 n = 1#64)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; change n = 1 at ht; omega
  simp [h1, h2]

private theorem cond_ne0_true (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (!(BitVec.ofNat 64 n == 0#64)) = true := by
  have hne : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; change n = 0 at ht; omega
  simp [hne]

private theorem cond_eq0_false (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  have := cond_ne0_true n hpos hlt; simp_all

private theorem cond_sub16_ne_true (k : Nat) (hk : k < 16) :
    (!(BitVec.ofNat 64 k - 16#64 == 0#64)) = true := by
  have hne : BitVec.ofNat 64 k - 16#64 ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat (by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 k) 16#64, h, BitVec.zero_add] : BitVec.ofNat 64 k = 16#64)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht; change k = 16 at ht; omega
  simp [hne]

private theorem cond_sub16_eq_false (k : Nat) (hk : k < 16) :
    (BitVec.ofNat 64 k - 16#64 == 0#64) = false := by
  have := cond_sub16_ne_true k hk; simp_all

private abbrev encWpBlk (e : EncEnv) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased encProg (encExt e) { tlsBase := 0#64 } (fun o _ => e.onExit o)) .erased
    (encExt e) { tlsBase := 0#64 } encFnLiveL1 ab post post (fun o _ => e.onExit o) bid args

/-! ## 4. Epilogue (Block 28) -/

private theorem enc_epilogue_v5 (e : EncEnv) {ab : AllocaId → BitVec 64}
    (outPtr selfPtr bufPts bufPolys : BitVec 64) (disc idx : BitVec 32)
    (pad0 pad1 pad4 : List (BitVec 8)) (srcXss : List (List GF16))
    (pbPts pbPolys : List (List (BitVec 8))) (postPhys postSlots : Nat)
    (hout_bnd : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4) (hpad1 : pad1.length = 4) (hpad4 : pad4.length = 4)
    (hsrc_len16 : srcXss.length = 16) (hpts_le : pbPts.length ≤ 16) (hpolys_le : pbPolys.length ≤ 16)
    (hne_pts : bufPts ≠ 0#64) (hal8_pts : bufPts.toNat % 8 = 0) (hbnd_pts : bufPts.toNat + 384 ≤ 2 ^ 64)
    (hne_polys : bufPolys ≠ 0#64) (hal8_polys : bufPolys.toNat % 8 = 0) (hbnd_polys : bufPolys.toNat + 384 ≤ 2 ^ 64) :
    (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 pbPts.length) ∗
      ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
      ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 pbPolys.length) ∗
      ptsToU32 (ab 0 + 0x30#64) .full idx ∗ ptsTo (ab 0 + 0x34#64) .full pad4 ∗
      scratch24 (ab 0 + 0x38#64) ∗ scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64) ∗
      ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
      Gf16VecSliceOwn e.Block (selfPtr + 8#64) srcXss ∗
      ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
      SpqrByteVecSliceOwn e.Block bufPts .full pbPts ∗
      ptsToUninit (bufPts + BitVec.ofNat 64 (pbPts.length * 24)) ((16 - pbPts.length) * 24) ∗ e.Block bufPts 384 ∗
      SpqrByteVecSliceOwn e.Block bufPolys .full pbPolys ∗
      ptsToUninit (bufPolys + BitVec.ofNat 64 (pbPolys.length * 24)) ((16 - pbPolys.length) * 24) ∗ e.Block bufPolys 384 ∗
      e.Heap postPhys postSlots) ⊢
      encWpBlk e ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic encFnLiveL1.allocas ab ∗
          matchGprList 0 rets fun _ =>
            ProtoPolyEncoderOwn e.Block outPtr .full { idx := idx, pts := pbPts, polys := pbPolys } ∗
            ptsToUninit selfPtr 0x190 ∗ e.Heap postPhys postSlots))
        28 [.int .w64 selfPtr, .int .w64 outPtr] := by
  prog_enter
  obtain ⟨wTail, hwTail⟩ := leBytes64_u32_pad4 idx pad4 hpad4
  let q0 : BitVec 128 := bufPts ++ 16#64
  let q1 : BitVec 128 := 16#64 ++ BitVec.ofNat 64 pbPts.length
  let q2 : BitVec 128 := BitVec.ofNat 64 pbPolys.length ++ bufPolys
  have hsp8 : ∀ p : BitVec 64,
      (ptsToU32 (p + 0x30#64) .full idx ∗ ptsTo (p + 0x34#64) .full pad4) = ptsToU64 (p + 0x30#64) .full wTail := fun p => by
    unfold ptsToU64 ptsToU32
    rw [← hwTail, ptsTo_append (by rw [show (leBytes32 idx).length = 4 from rfl, hpad4]; decide),
      show (leBytes32 idx).length = 4 from rfl, BitVec.add_assoc]; rfl
  have hq0_ab := out_q0_split (ab 0) 16#64 bufPts
  have hq1_ab := by
    have := out_q0_split (ab 0 + 0x10#64) (BitVec.ofNat 64 pbPts.length) 16#64
    rwa [BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl] at this
  have hq2_ab := by
    have := out_q0_split (ab 0 + 0x20#64) bufPolys (BitVec.ofNat 64 pbPolys.length)
    rwa [BitVec.add_assoc, show (0x20#64 : BitVec 64) + 8#64 = 0x28#64 from rfl] at this
  prog_alloca_split outPtr into [16, 16, 16, 8]
  rw [← AtomSep.sepConj_assoc (ptsToU64 (ab 0) .full 16#64), ← hq0_ab,
    ← AtomSep.sepConj_assoc (ptsToU64 (ab 0 + 0x10#64) .full _), ← hq1_ab,
    ← AtomSep.sepConj_assoc (ptsToU64 (ab 0 + 0x20#64) .full _), ← hq2_ab,
    ← AtomSep.sepConj_assoc (ptsToU32 (ab 0 + 0x30#64) .full _), hsp8 (ab 0),
    ← flatVecSliceOwn_eq_gf16VecSliceOwn e.Block (selfPtr + 8#64) srcXss]
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (xs := [selfPtr + 8#64]) (hNone := rfl)
    (hExt := Or.inr (Or.inr ⟨rfl, rfl, selfPtr + 8#64, srcXss.map gf16ListLeBytes, postPhys, postSlots, rfl⟩))
    (hArgs := rfl) (hLen := rfl)
    (hPre := Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega,
        by simp [hsrc_len16]⟩ Entails.rfl))) ?_
  have hself_rec :
      (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToUninit (selfPtr + 8#64) 384 ∗
        ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1) ⊢
      |==> ptsToUninit selfPtr 0x190 := by
    have ha := pair_u32_pad4_to_uninit8 selfPtr disc pad0 hpad0 (by omega)
    have hb : (ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1) ⊢
        |==> ptsToUninit (selfPtr + 0x188#64) 8 := by
      simpa [BitVec.add_assoc] using pair_u32_pad4_to_uninit8 (selfPtr + 0x188#64) idx pad1 hpad1
        (by rw [BitVec.toNat_add, show (0x188#64 : BitVec 64).toNat = 392 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
    refine Entails.trans (by sep_perm)
      (Entails.trans (AtomSep.bupd_pair ha (AtomSep.bupd_pair (bupd_intro (ptsToUninit (selfPtr + 8#64) 384)) hb)) (bupd_mono ?_))
    rw [show ptsToUninit selfPtr 0x190 = ptsToUninit selfPtr (8 + 392) from rfl, ptsToUninit_add (by decide),
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show ptsToUninit (selfPtr + 8#64) 392 = ptsToUninit (selfPtr + 8#64) (384 + 8) from rfl,
      ptsToUninit_add (by decide),
      show selfPtr + 8#64 + BitVec.ofNat 64 384 = selfPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl]; exact Entails.rfl
  have hout_fold :
      (ptsTo outPtr .full (leBytes128 q0) ∗ ptsTo (outPtr + 0x10#64) .full (leBytes128 q1) ∗
        ptsTo (outPtr + 0x20#64) .full (leBytes128 q2) ∗ ptsToU64 (outPtr + 0x30#64) .full wTail ∗
        SpqrByteVecSliceOwn e.Block bufPts .full pbPts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (pbPts.length * 24)) ((16 - pbPts.length) * 24) ∗ e.Block bufPts 384 ∗
        SpqrByteVecSliceOwn e.Block bufPolys .full pbPolys ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (pbPolys.length * 24)) ((16 - pbPolys.length) * 24) ∗ e.Block bufPolys 384) ⊢
      ProtoPolyEncoderOwn e.Block outPtr .full { idx := idx, pts := pbPts, polys := pbPolys } := by
    rw [out_q0_split outPtr, out_q0_split (outPtr + 0x10#64), out_q0_split (outPtr + 0x20#64), ← hsp8 outPtr]
    simp only [BitVec.add_assoc]; unfold ProtoPolyEncoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine pure_sepConj_intro_left ⟨hout_bnd, hpad4⟩ ?_
    have hnp := fold_nested_cap16 e.Block outPtr bufPts pbPts (by omega) hpts_le hne_pts hal8_pts hbnd_pts
    have hnq := fold_nested_cap16 e.Block (outPtr + 0x18#64) bufPolys pbPolys
      (by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
      hpolys_le hne_polys hal8_polys hbnd_polys
    simp only [BitVec.add_assoc] at hnq; sep_rw [hnp, hnq]; sep_perm
  prog_steps_block
  rw [show encFnLiveL1.allocas = [{ size := 128, align := 16 }] from rfl]
  dsimp only [wpTerm, envGetList, matchGprList, Val.encodeLE, midAllocaRes, midAllocaResAux]
  have hab_rec :
      (ptsTo (ab 0) .full (leBytes128 q0) ∗ ptsTo (ab 0 + 0x10#64) .full (leBytes128 q1) ∗
        ptsTo (ab 0 + 0x20#64) .full (leBytes128 q2) ∗ ptsTo (ab 0 + 0x30#64) .full (leBytes64 wTail) ∗
        scratch24 (ab 0 + 0x38#64) ∗ scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64)) ⊢
      |==> ptsToUninit (ab 0) 128 := by
    have h72 : (scratch24 (ab 0 + 0x38#64) ∗ scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64)) ⊢
        |==> ptsToUninit (ab 0 + 0x38#64) 72 := by
      refine Entails.trans (AtomSep.bupd_pair (scratch24_to_uninit _)
        (AtomSep.bupd_pair (scratch24_to_uninit _) (scratch24_to_uninit _))) (bupd_mono ?_)
      rw [show ptsToUninit (ab 0 + 0x38#64) 72 = ptsToUninit (ab 0 + 0x38#64) (24 + 48) from rfl,
        ptsToUninit_add (by decide),
        show ab 0 + 0x38#64 + BitVec.ofNat 64 24 = ab 0 + 0x50#64 by rw [BitVec.add_assoc]; rfl,
        show ptsToUninit (ab 0 + 0x50#64) 48 = ptsToUninit (ab 0 + 0x50#64) (24 + 24) from rfl,
        ptsToUninit_add (by decide),
        show ab 0 + 0x50#64 + BitVec.ofNat 64 24 = ab 0 + 0x68#64 by rw [BitVec.add_assoc]; rfl]; exact Entails.rfl
    have h80 := bupd_ptsTo_uninit_prepend (ab 0 + 0x30#64) (leBytes64 wTail) 8 72 rfl (by decide) (by simpa [BitVec.add_assoc] using h72)
    have h96 := bupd_ptsTo_uninit_prepend (ab 0 + 0x20#64) (leBytes128 q2) 16 80 rfl (by decide) (by simpa [BitVec.add_assoc] using h80)
    have h112 := bupd_ptsTo_uninit_prepend (ab 0 + 0x10#64) (leBytes128 q1) 16 96 rfl (by decide) (by simpa [BitVec.add_assoc] using h96)
    exact bupd_ptsTo_uninit_prepend (ab 0) (leBytes128 q0) 16 112 rfl (by decide) (by simpa [show BitVec.ofNat 64 16 = 0x10#64 from rfl] using h112)
  refine Entails.trans (by unfold ptsToU64; sep_perm)
    (Entails.trans (AtomSep.bupd_pair hab_rec
      (AtomSep.bupd_pair (Entails.trans hout_fold (bupd_intro _))
        (AtomSep.bupd_pair hself_rec (bupd_intro (e.Heap postPhys postSlots))))) (bupd_mono ?_))
  exact sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (Entails.of_eq (AtomSep.sepConj_emp _).symm))

/-! ## 5. Polys Arm Loops (Blocks 8→9→10→12, 5→…→14→4) -/

private theorem polys_one_bucket_v5 (e : EncEnv) {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPolys : BitVec 64) (hbnd_out : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (xs : List GF16) (k phys slots : Nat) (R : SepProp)
    (hk : k < 16) (hmax : xs.length * 2 ≤ e.maxReq)
    (hphys : (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) ≤ phys)
    (hslots : (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) ≤ slots)
    (hcont :
      let phys' := phys - if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)
      let slots' := slots - if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)
      let Pnext :=
        ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
        scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64) ∗
        SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        SpqrByteVecOwn e.Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
        e.Heap phys' slots' ∗ R
      if k + 1 = 16 then
        Pnext ⊢ encWpBlk e ab post 28 [.int .w64 selfPtr, .int .w64 outPtr]
      else
        Pnext ⊢ encWpBlk e ab post 5
          [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr, .int .w64 (ab 0 + 128#64),
            .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 (ab 0), .int .w64 24#64, .int .w64 1#64,
            .int .w64 (BitVec.ofNat 64 (k + 1))]) :
    (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
      ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗
      scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64) ∗
      SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
      ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗ e.Heap phys slots ∗ R) ⊢
      encWpBlk e ab post 5
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr, .int .w64 (ab 0 + 128#64),
          .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0), .int .w64 24#64, .int .w64 1#64,
          .int .w64 (BitVec.ofNat 64 k)] := by
  have hstep14 : ∀ (capB : Nat) (ptrB : BitVec 64) (phys' slots' : Nat) (R' : SepProp),
      ((ptsTo (bufPolys + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
        ptsToU64 (bufPolys + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        R') ⊢ SpqrByteVecOwn e.Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      phys' = phys - (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) →
      slots' = slots - (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) →
      (scratch24 (ab 0 + 0x50#64) ∗
        ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗
        ptsTo (ab 0 + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) ∗
        ptsToU64 (ab 0 + 0x78#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗ e.Heap phys' slots' ∗ R' ∗ R) ⊢
      encWpBlk e ab post 14
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr, .int .w64 (ab 0 + 128#64),
          .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0), .int .w64 24#64, .int .w64 1#64,
          .int .w64 (BitVec.ofNat 64 k)] := by
    intro capB ptrB phys' slots' R' hpack hp' hs'; subst hp' hs'
    rw [← leBytes128_pair64]
    refine scratch24_elim fun s0 s1 s2 => ?_
    rw [← AtomSep.sepConj_assoc (ptsToU64 (ab 0 + 0x50#64) .full s0), ← out_q0_split]
    prog_enter; prog_steps_block
    rw [ite_true_branch (cond_sub16_ne_true k hk), split_uninit24 (bufPolys + BitVec.ofNat 64 (k * 24))]
    prog_enter; prog_steps_block
    simp only [k_succ_eq, Val.encodeLE]
    have hpack50 := scratch24_of_pair128 (ab 0 + 0x50#64) (BitVec.ofNat 64 capB) ptrB (BitVec.ofNat 64 (xs.length * 2))
    have hpack68 := scratch24_of_pair128 (ab 0 + 0x68#64) (BitVec.ofNat 64 capB) ptrB (BitVec.ofNat 64 (xs.length * 2))
    simp only [BitVec.add_assoc] at hpack50 hpack68
    by_cases hk16 : k + 1 = 16
    · rw [ite_true_branch (by rw [hk16]; decide)]; simp only [hk16, ↓reduceIte] at hcont
      refine Entails.trans ?_ hcont; rw [hk16]; sep_rw [hpack50, hpack68, hpack]; unfold ptsToU64; sep_perm
    · rw [ite_false_branch (cond_sub16_eq_false (k + 1) (by omega))]; simp only [hk16, ↓reduceIte] at hcont
      refine Entails.trans ?_ hcont; sep_rw [hpack50, hpack68, hpack]; unfold ptsToU64; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
      SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗ _) ?_
  refine gf16_flat_vec_elim fun capS bufS _ hss_le _ hss_63 _ _ _ hss_pack => ?_
  prog_enter; prog_steps_block
  rcases xs with _ | ⟨g0, rest0⟩
  · simp only [List.length_nil] at hss_pack ⊢
    rw [ite_true_branch (by decide)]
    refine Entails.trans (by sep_perm : _ ⊢ scratch24 (ab 0 + 0x68#64) ∗ _) (scratch24_elim fun t0 t1 t2 => ?_)
    prog_enter; prog_steps_block 6; prog_term
    refine Entails.trans ?_ (hstep14 0 1#64 phys slots emp ?_ (by simp) (by simp))
    · rw [← pair64_eq]; sep_rw [hss_pack]; unfold ptsToU64; sep_perm
    · simp only [gf16SerializeBe, List.flatMap_nil, List.length_nil, Nat.zero_mul, AtomSep.sepConj_emp]
      exact pack_byte_vec_nil e.Block _ (outer_slot_bnd24 hbnd_out hk)
  · have hlen2_63 : (g0 :: rest0).length * 2 < 2 ^ 63 := by omega
    have hcap_ne0 : capS ≠ 0 := by simp only [List.length_cons] at hss_le; omega
    rw [ite_false_branch (cond_eq0_false (g0 :: rest0).length (by simp) (by omega))]
    simp only [bv_lsl1_eq hlen2_63]
    prog_enter; prog_steps_block
    prog_ext_call! (encExt_shim e) => _
    prog_steps_block
    prog_ext_call! (encExt_alloc e phys slots) => innerBuf
    · rw [bv_lsl1_toNat hlen2_63, show (1#64 : BitVec 64).toNat = 1 from rfl]
      simp only [show ((g0 :: rest0).length * 2 = 0) = False by simp, ↓reduceIte] at hphys hslots
      exact ⟨by simp; omega, hmax, by decide, by simp; omega, hphys, hslots⟩
    simp only [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hne_in, _, hbnd_in⟩ => ?_
    rw [bv_lsl1_toNat hlen2_63] at hbnd_in ⊢
    prog_steps_block
    rw [ite_false_branch (beq_eq_false_iff_ne.mpr hne_in)]
    refine Entails.trans (by sep_perm : _ ⊢ scratch24 (ab 0 + 0x68#64) ∗ _) (scratch24_elim fun t0 t1 t2 => ?_)
    simp only [hcap_ne0, ↓reduceIte]
    prog_enter; prog_steps_block 8
    have hloop := inner_gf16_loop_v5 (ab 0 + 0x68#64) (ab 0 + 0x78#64) bufS innerBuf (rest0.length + 1)
      (fun j rem => encWpBlk e ab post 8
        [.int .w64 innerBuf, .int .w64 (BitVec.ofNat 64 (j * 2)),
          .int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr, .int .w64 (ab 0 + 128#64),
          .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0), .int .w64 24#64, .int .w64 1#64,
          .int .w64 (bufS + BitVec.ofNat 64 (j * 2)), .int .w64 (BitVec.ofNat 64 rem)])
      (encWpBlk e ab post 12
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr, .int .w64 (ab 0 + 128#64),
          .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0), .int .w64 24#64, .int .w64 1#64])
      (fun j m g R' hN hlt63 hc => by
        prog_enter; prog_steps_block
        rw [show BitVec.ofNat 64 ((rest0.length + 1) * 2) - BitVec.ofNat 64 (j * 2) = BitVec.ofNat 64 ((m + 1) * 2) by
            rw [show rest0.length + 1 = j + (m + 1) by omega, gf16_sub_cap],
          ite_false_branch (cond_cap_false ((m + 1) * 2) (by omega) (by omega))]
        rcases m with _ | m'
        · prog_enter; prog_steps_block; prog_enter; prog_term
          refine Entails.trans ?_ hc
          rw [gf16_next2, gf16_rev16_pts]; dsimp only [Val.encodeLE, Val.as64]; unfold ptsToU64; sep_perm
        · prog_enter; prog_steps_block
          have hsub1 : BitVec.ofNat 64 (m' + 1 + 1) - 1#64 = BitVec.ofNat 64 (m' + 1) := by
            rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
          rw [hsub1, ite_true_branch (cond_ne0_true (m' + 1) (by omega) (by omega))]
          simp only [gf16_off_add2, gf16_next2]
          refine Entails.trans ?_ hc
          rw [gf16_rev16_pts]; dsimp only [Val.encodeLE, Val.as64]; unfold ptsToU64; sep_perm)
      rest0 g0 0
      (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗ scratch24 (ab 0 + 0x50#64) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (g0 :: rest0).length) ∗
        ptsToUninit (bufS + BitVec.ofNat 64 ((g0 :: rest0).length * 2)) ((capS - (g0 :: rest0).length) * 2) ∗
        e.Block bufS (capS * 2) ∗ ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
        e.Block innerBuf ((g0 :: rest0).length * 2) ∗
        e.Heap (phys - e.allocPhys ((g0 :: rest0).length * 2)) (slots - e.allocSlots ((g0 :: rest0).length * 2)) ∗ R)
      (by omega) (by simp only [List.length_cons] at hlen2_63; omega)
    simp only [Nat.zero_mul, BitVec.add_zero] at hloop
    refine Entails.trans ?_ (hloop ?_)
    · simp only [List.length_cons]; rw [← pair64_eq]; unfold ptsToU64; sep_perm
    · prog_enter; prog_pure_n 1; dsimp only [wpOps]
      refine Entails.trans ?_ (Entails.of_eq (ProofLib.V4.wpOp_load_erased_eq
        (progArch arm64V4Arch .erased encProg (encExt e) { tlsBase := 0#64 } (fun o _ => e.onExit o))
        (encExt e) { tlsBase := 0#64 } ab (fun o _ => e.onExit o) .w64 0 _ _).symm)
      dsimp only [envGet, List.getD, Val.as64]
      refine Entails.trans ?_ (ProofLib.V4.uninitBupd_intro
        (progArch arm64V4Arch .erased encProg (encExt e) { tlsBase := 0#64 } (fun o _ => e.onExit o)).logic _)
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 k)) ∗ _)
        (Entails.trans ?_ (AtomSep.sepOr_intro_left _ _))
      refine Entails.trans ?_ (sepExists_intro _ AtomSep.Dfrac.full)
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 (BitVec.ofNat 64 k)))
      refine pure_sepConj_intro_left rfl (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
      dsimp only [Val.decodeLE, wpTerm, envGetList, envGet, List.getD]
      rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
      refine Entails.trans ?_
        (hstep14 ((g0 :: rest0).length * 2) innerBuf
          (phys - e.allocPhys ((g0 :: rest0).length * 2)) (slots - e.allocSlots ((g0 :: rest0).length * 2))
          (ptsTo innerBuf .full (gf16SerializeBe (g0 :: rest0)) ∗ e.Block innerBuf ((g0 :: rest0).length * 2))
          ?_ (by simp) (by simp))
      · simp only [List.length_cons, List.getElem?_cons_zero, Option.getD]
        have hp' := hss_pack; simp only [hcap_ne0, ↓reduceIte] at hp'; sep_rw [hp']
        change (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 k)) ⊢ _
        sep_perm
      · exact pack_gf16_be_pos e.Block _ innerBuf g0 rest0 (outer_slot_bnd24 hbnd_out hk) hlen2_63 hne_in hbnd_in

/-! ## 6. Points Arm Loops (Blocks 21→22→23, 18→…→26→17) -/

private theorem pts_one_bucket_v5 (e : EncEnv) {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPts : BitVec 64) (hbnd_out : bufPts.toNat + 384 ≤ 2 ^ 64)
    (xs : List GF16) (k phys slots : Nat) (R : SepProp)
    (hk : k < 16) (hmax : xs.length * 2 ≤ e.maxReq)
    (hphys : (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) ≤ phys)
    (hslots : (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) ≤ slots)
    (hcont :
      let phys' := phys - if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)
      let slots' := slots - if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)
      let Pnext :=
        ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗ scratch24 (ab 0 + 0x38#64) ∗
        SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        SpqrByteVecOwn e.Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
        e.Heap phys' slots' ∗ R
      if k + 1 = 16 then
        Pnext ⊢ encWpBlk e ab post 28 [.int .w64 selfPtr, .int .w64 outPtr]
      else
        Pnext ⊢ encWpBlk e ab post 18
          [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr,
            .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 24#64, .int .w64 1#64]) :
    (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗ scratch24 (ab 0 + 0x38#64) ∗
      SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
      ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗ e.Heap phys slots ∗ R) ⊢
      encWpBlk e ab post 18
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr,
          .int .w64 (BitVec.ofNat 64 k), .int .w64 24#64, .int .w64 1#64] := by
  have hstep26 : ∀ (capB : Nat) (ptrB : BitVec 64) (phys' slots' : Nat) (R' : SepProp),
      ((ptsTo (bufPts + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
        ptsToU64 (bufPts + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        R') ⊢ SpqrByteVecOwn e.Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      phys' = phys - (if xs.length * 2 = 0 then 0 else e.allocPhys (xs.length * 2)) →
      slots' = slots - (if xs.length * 2 = 0 then 0 else e.allocSlots (xs.length * 2)) →
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsTo (ab 0 + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) ∗
        ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗ e.Heap phys' slots' ∗ R' ∗ R) ⊢
      encWpBlk e ab post 26
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr,
          .int .w64 (BitVec.ofNat 64 k), .int .w64 24#64, .int .w64 1#64] := by
    intro capB ptrB phys' slots' R' hpack hp' hs'; subst hp' hs'
    rw [← leBytes128_pair64]
    prog_enter; prog_steps_block
    rw [ite_true_branch (cond_sub16_ne_true k hk), split_uninit24 (bufPts + BitVec.ofNat 64 (k * 24))]
    prog_enter; prog_steps_block
    simp only [k_succ_eq, Val.encodeLE]
    have hpack38 := scratch24_of_pair128 (ab 0 + 0x38#64) (BitVec.ofNat 64 capB) ptrB (BitVec.ofNat 64 (xs.length * 2))
    simp only [BitVec.add_assoc] at hpack38
    by_cases hk16 : k + 1 = 16
    · rw [ite_true_branch (by rw [hk16]; decide)]; simp only [hk16, ↓reduceIte] at hcont
      refine Entails.trans ?_ hcont; rw [hk16]; sep_rw [hpack38, hpack]; unfold ptsToU64; sep_perm
    · rw [ite_false_branch (cond_sub16_eq_false (k + 1) (by omega))]; simp only [hk16, ↓reduceIte] at hcont
      refine Entails.trans ?_ hcont; sep_rw [hpack38, hpack]; unfold ptsToU64; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
      SpqrFlatVecOwn e.Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗ _) ?_
  refine gf16_flat_vec_elim fun capS bufS _ hss_le _ hss_63 _ _ _ hss_pack => ?_
  prog_enter; prog_steps_block
  rcases xs with _ | ⟨g0, rest0⟩
  · simp only [List.length_nil] at hss_pack ⊢
    rw [ite_true_branch (by decide)]
    refine Entails.trans (by sep_perm : _ ⊢ scratch24 (ab 0 + 0x38#64) ∗ _) (scratch24_elim fun t0 t1 t2 => ?_)
    prog_enter; prog_steps_block 6; prog_term
    refine Entails.trans ?_ (hstep26 0 1#64 phys slots emp ?_ (by simp) (by simp))
    · rw [← pair64_eq]; sep_rw [hss_pack]; unfold ptsToU64; sep_perm
    · simp only [gf16SerializeBe, List.flatMap_nil, List.length_nil, Nat.zero_mul, AtomSep.sepConj_emp]
      exact pack_byte_vec_nil e.Block _ (outer_slot_bnd24 hbnd_out hk)
  · have hlen2_63 : (g0 :: rest0).length * 2 < 2 ^ 63 := by omega
    have hcap_ne0 : capS ≠ 0 := by simp only [List.length_cons] at hss_le; omega
    rw [ite_false_branch (cond_eq0_false (g0 :: rest0).length (by simp) (by omega))]
    simp only [bv_lsl1_eq hlen2_63]
    prog_enter
    prog_ext_call! (encExt_shim e) => _
    prog_steps_block
    prog_ext_call! (encExt_alloc e phys slots) => innerBuf
    · rw [bv_lsl1_toNat hlen2_63, show (1#64 : BitVec 64).toNat = 1 from rfl]
      simp only [show ((g0 :: rest0).length * 2 = 0) = False by simp, ↓reduceIte] at hphys hslots
      exact ⟨by simp; omega, hmax, by decide, by simp; omega, hphys, hslots⟩
    simp only [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hne_in, _, hbnd_in⟩ => ?_
    rw [bv_lsl1_toNat hlen2_63] at hbnd_in ⊢
    prog_steps_block
    rw [ite_false_branch (beq_eq_false_iff_ne.mpr hne_in)]
    refine Entails.trans (by sep_perm : _ ⊢ scratch24 (ab 0 + 0x38#64) ∗ _) (scratch24_elim fun t0 t1 t2 => ?_)
    simp only [hcap_ne0, ↓reduceIte]
    prog_enter; prog_steps_block 8
    have hloop := inner_gf16_loop_v5 (ab 0 + 0x38#64) (ab 0 + 0x48#64) bufS innerBuf (rest0.length + 1)
      (fun j rem => encWpBlk e ab post 21
        [.int .w64 innerBuf, .int .w64 (BitVec.ofNat 64 (j * 2)),
          .int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr,
          .int .w64 (bufS + BitVec.ofNat 64 (j * 2)), .int .w64 (BitVec.ofNat 64 k),
          .int .w64 24#64, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 rem)])
      (encWpBlk e ab post 26
        [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 baseSlicePtr,
          .int .w64 (BitVec.ofNat 64 k), .int .w64 24#64, .int .w64 1#64])
      (fun j m g R' hN hlt63 hc => by
        prog_enter; prog_steps_block
        rw [show BitVec.ofNat 64 ((rest0.length + 1) * 2) - BitVec.ofNat 64 (j * 2) = BitVec.ofNat 64 ((m + 1) * 2) by
            rw [show rest0.length + 1 = j + (m + 1) by omega, gf16_sub_cap],
          ite_false_branch (cond_cap_false ((m + 1) * 2) (by omega) (by omega))]
        rcases m with _ | m'
        · prog_enter; prog_steps_block; prog_enter; prog_term
          refine Entails.trans ?_ hc
          rw [gf16_next2, gf16_rev16_pts]; dsimp only [Val.encodeLE, Val.as64]; unfold ptsToU64; sep_perm
        · prog_enter; prog_steps_block
          have hsub1 : BitVec.ofNat 64 (m' + 1 + 1) - 1#64 = BitVec.ofNat 64 (m' + 1) := by
            rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
          rw [hsub1, ite_true_branch (cond_ne0_true (m' + 1) (by omega) (by omega))]
          simp only [gf16_off_add2, gf16_next2]
          refine Entails.trans ?_ hc
          rw [gf16_rev16_pts]; dsimp only [Val.encodeLE, Val.as64]; unfold ptsToU64; sep_perm)
      rest0 g0 0
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (g0 :: rest0).length) ∗
        ptsToUninit (bufS + BitVec.ofNat 64 ((g0 :: rest0).length * 2)) ((capS - (g0 :: rest0).length) * 2) ∗
        e.Block bufS (capS * 2) ∗ ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗
        e.Block innerBuf ((g0 :: rest0).length * 2) ∗
        e.Heap (phys - e.allocPhys ((g0 :: rest0).length * 2)) (slots - e.allocSlots ((g0 :: rest0).length * 2)) ∗ R)
      (by omega) (by simp only [List.length_cons] at hlen2_63; omega)
    simp only [Nat.zero_mul, BitVec.add_zero] at hloop
    refine Entails.trans ?_ (hloop ?_)
    · simp only [List.length_cons]; rw [← pair64_eq]; unfold ptsToU64; sep_perm
    · refine Entails.trans ?_
        (hstep26 ((g0 :: rest0).length * 2) innerBuf
          (phys - e.allocPhys ((g0 :: rest0).length * 2)) (slots - e.allocSlots ((g0 :: rest0).length * 2))
          (ptsTo innerBuf .full (gf16SerializeBe (g0 :: rest0)) ∗ e.Block innerBuf ((g0 :: rest0).length * 2))
          ?_ (by simp) (by simp))
      · simp only [List.length_cons]
        have hp' := hss_pack; simp only [hcap_ne0, ↓reduceIte] at hp'
        sep_rw [hp']; sep_perm
      · exact pack_gf16_be_pos e.Block _ innerBuf g0 rest0 (outer_slot_bnd24 hbnd_out hk) hlen2_63 hne_in hbnd_in

/-! ## 7. Entry & Top-Level `AbiCallOk` Theorems -/

public theorem poly_encoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  let e : EncEnv := ⟨onExit, pl, Heap, Block, maxReq, allocPhys, allocSlots⟩
  have hLinked := encLinked e allocSN deallocSN hpl hcode hcode_drop hshim_ok halloc_ok hdealloc_ok
  have hCc0 : (encExt e).callConvs.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by
    change spqrPolyEncIntoPb_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false); decide
  refine abiCallOk_of_wpProgCall_gpr (sym := encSym) (ccId := 0) (nArgs := 2) (nRets := 0)
    (tp := 0#64) hLinked hCc0 (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = outPtr ∧ a1 = selfPtr ∧
          outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
          (∀ r ∈ encIntoPbReqs enc, r ≤ maxReq) ∧
          2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc) ≤ physAvail ∧
          2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn Block selfPtr .full enc ∗ Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      ProtoPolyEncoderOwn Block outPtr .full enc.intoPb ∗ ptsToUninit selfPtr 0x190 ∗
      Heap (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
        (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc))))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hxs => ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hxs
  dsimp only []
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hro_190 (roDataAtomLoaded_noRelocs rfl))) ?_
  rw [AtomSep.sepConj_left_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨ha0, ha1, hout_bnd, hmax, hphys, hslots⟩ => ?_
  subst a0; subst a1
  let disc : BitVec 32 := match enc.s with | .points _ => 0#32 | .polys _ => 1#32
  let srcXss : List (List GF16) :=
    match enc.s with | .points pts => pts.map Point.value | .polys polys => polys.map Poly.coefficients
  have henc_own :
      PolyEncoderOwn Block selfPtr .full enc ⊢
        ∃ₛ pad0 pad1 : List (BitVec 8),
          ⌜(selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4) ∧ srcXss.length = 16⌝ ∗
          ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
          Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
          ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 := by
    unfold PolyEncoderOwn; dsimp only [disc, srcXss]
    cases enc.s <;> simp only [pointSliceOwn_eq_gf16VecSliceOwn, polySliceOwn_eq_gf16VecSliceOwn, List.length_map] <;>
      exact AtomSep.sepExists_mono fun pad0 => AtomSep.sepExists_mono fun pad1 =>
        AtomSep.pure_sepConj_elim_left fun hp =>
          Entails.trans (by sep_perm : _ ⊢ ⌜_ = 16⌝ ∗
            (ptsToU32 selfPtr .full _ ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗ Gf16VecSliceOwn Block (selfPtr + 8#64) _ ∗
              ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1))
            (AtomSep.pure_sepConj_elim_left fun hq => pure_sepConj_intro_left ⟨hp, hq⟩ Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢ PolyEncoderOwn Block selfPtr .full enc ∗
    (ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes ∗
      ptsToUninit outPtr 0x38 ∗ Heap physAvail slotsAvail)) (Entails.trans (sepConj_mono_left _ henc_own) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad0 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad1 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨⟨hself_bnd, hpad0, hpad1⟩, hsrc_len16⟩ => ?_
  prog_inline; intro ab _
  have hab_lhs : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep encFnLiveL1.allocas ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) := rfl
  refine Entails.trans (by rw [hab_lhs, AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; exact Entails.rfl)
    (AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_)
  prog_alloca_split (ab 0) into [52, 76]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 0x34#64) 76 ∗ _) ?_
  apply wpProgOps_call_materialize_uninit (A := arm64V4Arch) (ab 0 + 0x34#64) 76
  intro pad76 hpad76
  refine wpProgCall_ext (A := arm64V4Arch) (spec := shimV4Spec) rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    (Entails.of_eq (emp_sepConj _).symm) fun rets => ?_
  rcases rets with _ | ⟨_, _⟩
  swap; · exact AtomSep.pure_sepConj_elim_left False.elim
  dsimp only [shimV4Spec, mkV4GprSpec, envGetList, List.map, matchGprList, List.reverse_nil, List.nil_append]
  change (emp ∗ ptsTo (ab 0 + 0x34#64) .full pad76 ∗ _) ⊢ _
  rw [emp_sepConj]
  refine Entails.trans (sepConj_mono_left _ (split_pad76 (ab 0) pad76 hpad76)) ?_
  let pad4 : List (BitVec 8) := pad76.take 4
  have hpad4 : pad4.length = 4 := by simp [pad4, hpad76]
  change ((ptsTo (ab 0 + 0x34#64) .full pad4 ∗ _) ∗ _) ⊢ _
  prog_steps_block
  prog_ext_call! (encExt_alloc e physAvail slotsAvail) => bufPts
  · dsimp only [e]
    rw [show (384#64 : BitVec 64).toNat = 384 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩
  simp only [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hne_pts, hal16_pts, hbnd_pts⟩ => ?_
  rw [show (384#64 : BitVec 64).toNat = 384 from rfl] at hbnd_pts ⊢
  prog_steps_block; rw [ite_false_branch (beq_eq_false_iff_ne.mpr hne_pts)]
  prog_enter; prog_steps_block
  prog_ext_call! (encExt_shim e) => _
  prog_steps_block
  prog_ext_call! (encExt_alloc e (physAvail - allocPhys 384) (slotsAvail - allocSlots 384)) => bufPolys
  · dsimp only [e]
    rw [show (384#64 : BitVec 64).toNat = 384 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩
  simp only [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hne_polys, hal16_polys, hbnd_polys⟩ => ?_
  rw [show (384#64 : BitVec 64).toNat = 384 from rfl] at hbnd_polys ⊢
  prog_steps_block; rw [ite_false_branch (beq_eq_false_iff_ne.mpr hne_polys)]
  prog_enter; prog_alloca_split (ab 0) into [8, 8, 16, 8, 8, 4]; prog_steps_block
  rw [show (progArch arm64V4Arch .erased encProg (encExt e) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (encExt e) 2 = pl.atomAddr cst16_off190Atom.id from rfl]
  prog_steps_block
  have hcst : Val.encodeLE MemW.w128 (Val.decodeLE MemW.w128 (List.take 16 (List.drop 0 cst16_off190Atom.bytes))) =
      leBytes64 0#64 ++ leBytes64 16#64 := by decide
  rw [hcst, ← pair64_eq]
  simp only [BitVec.add_assoc, show (0x10#64 : BitVec 64) + 8#64 = 0x18#64 from rfl, Val.encodeLE]
  have hreqs : encIntoPbReqs enc = srcXss.map (fun b => b.length * 2) := by
    cases hs' : enc.s <;> simp [encIntoPbReqs, srcXss, hs', List.map_map, Function.comp]
  have hpb : enc.intoPb = match enc.s with
      | .points _ => { idx := enc.idx, pts := srcXss.map gf16SerializeBe, polys := [] }
      | .polys _ => { idx := enc.idx, pts := [], polys := srcXss.map gf16SerializeBe } := by
    cases hs' : enc.s <;> simp [PolyEncoder.intoPb, Poly.serialize, srcXss, gf16SerializeBe, hs', List.map_map, Function.comp]
  have hphys_sub : physAvail - allocPhys 384 - allocPhys 384 - intoPbCostGen allocPhys (encIntoPbReqs enc) =
      physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)) := by omega
  have hslots_sub : slotsAvail - allocSlots 384 - allocSlots 384 - intoPbCostGen allocSlots (encIntoPbReqs enc) =
      slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)) := by omega
  rcases hsrc_cons : srcXss with _ | ⟨xs0, rest0⟩
  · rw [hsrc_cons] at hsrc_len16; simp at hsrc_len16
  have hrest0_len : 0 + rest0.length + 1 = 16 := by rw [hsrc_cons] at hsrc_len16; simp at hsrc_len16; omega
  have hmax_all : ∀ b ∈ (xs0 :: rest0), b.length * 2 ≤ maxReq := fun b hb =>
    hmax (b.length * 2) (by rw [hreqs, hsrc_cons]; exact List.mem_map_of_mem hb)
  have hphys_rem : intoPbCostGen allocPhys ((xs0 :: rest0).map (fun b => b.length * 2)) ≤
      physAvail - allocPhys 384 - allocPhys 384 := by rw [← hsrc_cons, ← hreqs]; omega
  have hslots_rem : intoPbCostGen allocSlots ((xs0 :: rest0).map (fun b => b.length * 2)) ≤
      slotsAvail - allocSlots 384 - allocSlots 384 := by rw [← hsrc_cons, ← hreqs]; omega
  have hepi := fun (d : BitVec 32) (pbPts pbPolys : List (List (BitVec 8))) h1 h2 =>
    enc_epilogue_v5 e (ab := ab) outPtr selfPtr bufPts bufPolys d enc.idx pad0 pad1 pad4 srcXss pbPts pbPolys
      (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
      (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))
      hout_bnd hself_bnd hab_bnd hpad0 hpad1 hpad4 hsrc_len16 h1 h2
      hne_pts (by omega) hbnd_pts hne_polys (by omega) hbnd_polys
  cases hs : enc.s with
  | points pts =>
    rw [show disc = 0#32 by simp [disc, hs], ite_true_branch (by decide)]
    prog_enter; prog_pure_n 7; prog_term; rw [hpb]; simp only [hs, hsrc_cons]
    refine Entails.trans ?_ (outer_loop_16_v5 e (selfPtr + 8#64) bufPts hbnd_pts
      (fun k => ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗ scratch24 (ab 0 + 0x38#64))
      (fun k => encWpBlk e ab _ 18 [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 (selfPtr + 8#64),
        .int .w64 (BitVec.ofNat 64 k), .int .w64 24#64, .int .w64 1#64])
      (encWpBlk e ab _ 28 [.int .w64 selfPtr, .int .w64 outPtr])
      (fun xs k phys slots R hk hm hp hs' hc =>
        Entails.trans (by sep_perm) (pts_one_bucket_v5 e selfPtr outPtr (selfPtr + 8#64) bufPts hbnd_pts
          xs k phys slots R hk hm hp hs'
          (by by_cases hk16 : k + 1 = 16 <;> simp only [hk16, ↓reduceIte] at hc ⊢ <;> exact Entails.trans (by sep_perm) hc)))
      rest0 xs0 0 (physAvail - allocPhys 384 - allocPhys 384) (slotsAvail - allocSlots 384 - allocSlots 384)
      (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗ ptsToU32 (ab 0 + 0x30#64) .full enc.idx ∗
        ptsTo (ab 0 + 0x34#64) .full pad4 ∗ scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64) ∗
        ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        Block bufPts 384 ∗ ptsToUninit bufPolys 384 ∗ Block bufPolys 384 ∗
        ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes)
      hrest0_len hmax_all hphys_rem hslots_rem ?_)
    · simp only [Nat.zero_mul, BitVec.add_zero, show (rest0.length + 1) * 24 = 384 by omega]
      dsimp only [e]; unfold ptsToU64 ptsToU32; sep_perm
    · dsimp only [e]
      simp only [Nat.zero_mul, BitVec.add_zero, ← hsrc_cons, ← hreqs, hphys_sub, hslots_sub]
      refine Entails.trans ?_ (hepi 0#32 (srcXss.map gf16SerializeBe) [] (by simp [hsrc_len16]) (by decide))
      simp only [List.length_map, List.length_nil, hsrc_len16,
        Nat.sub_self, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero, ptsToUninit_zero, SpqrByteVecSliceOwn]
      dsimp only [e]; sep_cancel
  | polys polys =>
    rw [show disc = 1#32 by simp [disc, hs], ite_false_branch (by decide)]
    prog_enter; prog_pure_n 11; prog_term; rw [hpb]; simp only [hs, hsrc_cons]
    refine Entails.trans ?_ (outer_loop_16_v5 e (selfPtr + 8#64) bufPolys hbnd_polys
      (fun k => ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗ scratch24 (ab 0 + 0x50#64) ∗ scratch24 (ab 0 + 0x68#64))
      (fun k => encWpBlk e ab _ 5 [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 (selfPtr + 8#64),
        .int .w64 (ab 0 + 128#64), .int .w64 (BitVec.ofNat 64 k), .int .w64 (ab 0),
        .int .w64 24#64, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 k)])
      (encWpBlk e ab _ 28 [.int .w64 selfPtr, .int .w64 outPtr])
      (fun xs k phys slots R hk hm hp hs' hc =>
        Entails.trans (by sep_perm) (polys_one_bucket_v5 e selfPtr outPtr (selfPtr + 8#64) bufPolys hbnd_polys
          xs k phys slots R hk hm hp hs'
          (by by_cases hk16 : k + 1 = 16 <;> simp only [hk16, ↓reduceIte] at hc ⊢ <;> exact Entails.trans (by sep_perm) hc)))
      rest0 xs0 0 (physAvail - allocPhys 384 - allocPhys 384) (slotsAvail - allocSlots 384 - allocSlots 384)
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full 0#64 ∗ ptsToU32 (ab 0 + 0x30#64) .full enc.idx ∗
        ptsTo (ab 0 + 0x34#64) .full pad4 ∗ scratch24 (ab 0 + 0x38#64) ∗
        ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        ptsToUninit bufPts 384 ∗ Block bufPts 384 ∗ Block bufPolys 384 ∗
        ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes)
      hrest0_len hmax_all hphys_rem hslots_rem ?_)
    · simp only [Nat.zero_mul, BitVec.add_zero, show (rest0.length + 1) * 24 = 384 by omega]
      dsimp only [e]; unfold ptsToU64 ptsToU32; sep_perm
    · dsimp only [e]
      simp only [Nat.zero_mul, BitVec.add_zero, ← hsrc_cons, ← hreqs, hphys_sub, hslots_sub]
      refine Entails.trans ?_ (hepi 1#32 [] (srcXss.map gf16SerializeBe) (by decide) (by simp [hsrc_len16]))
      simp only [List.length_map, List.length_nil, hsrc_len16,
        Nat.sub_self, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero, ptsToUninit_zero, SpqrByteVecSliceOwn]
      dsimp only [e]; sep_cancel

/-- `AllocIface`-parameterized `PolyEncoder::into_pb` contract. -/
public theorem poly_encoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_encoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hro_190 hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`). -/
public theorem poly_encoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_encoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hro_190 hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyEncoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb
