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
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PolyDecIntoPbDecomp

/-!
# SPQR v1.6.0 `PolyDecoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract for `spqr::encoding::polynomial::PolyDecoder::into_pb`
(`polyDecoderIntoPbAtom`) via ProofLib V5 (`ProofLib.Arm64.V5`, Tier 0 `MidProg` / `wpProgCall`)
over the placement-generic `GeneratedLean.VDec.SpqrV5PolyDecIntoPbDecomp` certificate.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32
  ptsToU64 ptsToUninit sepConj_assoc emp_sepConj sepConj_mono_right sepConj_mono_left
  sepExists_intro pure_sepConj_intro_left bupd_mono bupd_sepConj bupd_intro
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoVerification.LibsignalSpqrV1 (Pt SortedSetPt PolyDecoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn ProtoPolyDecoderOwn
  ptListLeBytes ptListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderIntoPbAtom dropGlueSortedSet16Atom
  ptListLeBytes_nil ptListLeBytes_cons)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (dealloc_noRefund_of_mallocng)
open LibsignalBinary.Proofs.Spqr.PolyDrop (drop_glue_sorted_set16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (intoPbCostGen intoPbPhysCost intoPbSlotsCost
  intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen decIntoPbReqs DecIntoPbPlacement
  leBytes32_rev32_orr_eq_pt_serialize leBytes128_pair64 leBytes64_pair32 leBytes64_u8_pad7
  bv_lsl2_eq bv_lsl2_toNat slot_off24_next outer_split24 outer_slot_bnd24
  k_succ_eq k_ne_16_of_lt ptSerialize_length flatMap_ptSerialize_length)
open ProofLib.V4 (V4Fn Val SymId V4CallSpec AllocaId)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith arm64V4Arch aapcs64CallConv
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg MidBlockCtx wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_seam)
open GeneratedLean.VDec.SpqrV5PolyDecIntoPbDecomp (spqrPolyDecIntoPb_cc spqrPolyDecIntoPb_ccTable
  spqrPolyDecIntoPb_hints spqrPolyDecIntoPb_l1)

public section

export LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbPhysCost intoPbSlotsCost decIntoPbReqs DecIntoPbPlacement
)

/-! ## 1. Top-Level `PolyDecoder::into_pb` Contract (`polyDecoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ maxReq) ∧
      allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts) ≤ physAvail ∧
      allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn Block selfPtr .full dec ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts)))
      (slotsAvail - (allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts)))

/-- AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ MAX_MALLOC_REQ) ∧
      mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts) ≤ physAvail ∧
      mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn m.Block selfPtr .full dec ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts)))
      (slotsAvail - (mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts)))

#derive_abi_frames polyDecoderIntoPbSpec

end

/-! ## 2. ProofLib V5 Live-Veneer Certificate, External Environment, & Linking -/

section V5Proof

private def decHintsLive : ProofLib.Arm64.V4.Arm64AtomHints :=
  { spqrPolyDecIntoPb_hints with
    blocks := spqrPolyDecIntoPb_hints.blocks.mapIdx fun i b =>
      if i == 9 || i == 12 || i == 14 then { b with insnsLen := 0, entryLocs := [], dead := true } else b }

private def decFnL1Live : V4Fn :=
  { spqrPolyDecIntoPb_l1 with
    blocks := spqrPolyDecIntoPb_l1.blocks.mapIdx fun i b =>
      if i == 9 || i == 12 || i == 14 then { params := [], ops := [], term := .unreachable }
      else { b with term := match b.term with
        | .condBr c tb ta eb ea => .condBr c tb (if tb == 9 || tb == 12 || tb == 14 then [] else ta)
            eb (if eb == 9 || eb == 12 || eb == 14 then [] else ea)
        | t => t } }

private def decFnL2Live : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased decFnL1Live ProofLib.V4.L2.L2Hints.default

private theorem decFnL1Live_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom polyDecoderIntoPbAtom spqrPolyDecIntoPb_ccTable decHintsLive decFnL1Live = true := by
  decide +kernel

private theorem decFnL1Live_no_tls : ProofLib.Arm64.V4.fnUsesTlsBase decFnL1Live = false := by decide

private theorem decLiveVeneers_of_placement {pl : LinkPlacement} (hpl : DecIntoPbPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded polyDecoderIntoPbAtom decHintsLive pl := by
  refine atomLiveVeneersLoaded_of_relocs ?_
  have hmem : ∀ r ∈ polyDecoderIntoPbAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (decHintsLive.blocks.any fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) = true →
      r.offset ∈ [48, 60, 164, 176, 348] := by decide
  intro r hr hkind ⟨b, hb, hnd, hlo, hhi⟩
  exact hpl.ven_dec_into_pb r.offset (hmem r hr hkind (List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩))

private def decIntoPbSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 6 => pl.atomAddr polyDecoderIntoPbAtom.id
  | s => match spqrPolyDecIntoPb_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend | none => 0#64

private def decIntoPbStackOf (allocSN deallocSN : Nat) : SymId → Nat
  | 0 => 0 | 1 => allocSN | 4 => 32 + deallocSN | 6 => 160 + max allocSN (32 + deallocSN) | _ => 0

private structure DecEnv where
  onExit : ProcessOutcome → Prop
  pl : LinkPlacement
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  maxReq : Nat
  allocPhys : Nat → Nat
  allocSlots : Nat → Nat

private def noAllocShimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (E : DecEnv) (phys slots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun | [sz, al] => (unifiedRdlAllocSpec E.Heap E.Block E.maxReq E.allocPhys E.allocSlots phys slots 0).pre
            { (default : AtomSep.MachineRegs) with x0 := sz, x1 := al }
         | _ => ⌜False⌝)
    (fun | [sz, al], [ptr] => (unifiedRdlAllocSpec E.Heap E.Block E.maxReq E.allocPhys E.allocSlots phys slots 0).post
            { (default : AtomSep.MachineRegs) with x0 := sz, x1 := al }
            { (default : AtomSep.MachineRegs) with x0 := ptr }
         | _, _ => ⌜False⌝)

private def drop16V4Spec (E : DecEnv) (basePtr : BitVec 64) (sets : List SortedSetPt) (phys slots : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun | [p] => ⌜p = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
            SortedSetSliceOwn E.Block basePtr .full sets ∗ E.Heap phys slots
         | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit basePtr 384 ∗ E.Heap phys slots)

private def decIntoPbExt (E : DecEnv) : Arm64EnvCtx where
  symAddr := decIntoPbSymAddr E.pl
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = noAllocShimV4Spec) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ phys slots, spec = allocV4Spec E phys slots) ∨
    (sym = 4 ∧ cc = 4 ∧ ∃ basePtr sets phys slots, spec = drop16V4Spec E basePtr sets phys slots)
  callsInd := fun _ _ _ => False
  callConvs := spqrPolyDecIntoPb_ccTable

private def decIntoPbMidFn : MidFn where
  fn := decFnL2Live
  cc := 0
  abPred := ProofLib.Arm64.V4.FrameChunksAbLayout decHintsLive.frameSize decHintsLive.chunks

private def decIntoPbProg : MidProg := MidProg.add MidProg.empty 6 decIntoPbMidFn

private theorem decIntoPb_linked (E : DecEnv) {ctx : SepProp} [hPers : SepPersistent ctx]
    (allocSN deallocSN : Nat) (hpl : DecIntoPbPlacement E.pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom E.pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom E.pl)
    (hshim_ok : AbiCallOk E.onExit (E.pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat, AbiCallOk E.onExit (E.pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec E.Heap E.Block E.maxReq E.allocPhys E.allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk E.onExit (E.pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec E.Heap E.Block ptr req phys slots deallocSN)) :
    Arm64ProgLinked E.onExit ctx decIntoPbProg (decIntoPbExt E) (decIntoPbStackOf allocSN deallocSN) .sysv := by
  have hExt : Arm64ExtSound E.onExit ctx (decIntoPbExt E) (decIntoPbStackOf allocSN deallocSN) .sysv := by
    intro sym ccId c sig spec hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, phys, slots, rfl⟩ | ⟨rfl, rfl, basePtr, sets, phys, slots, rfl⟩
    · have hcc_eq : c = aapcs64CallConv 0 0 0 0 false := Option.some.inj hcc.symm; subst hcc_eq
      rw [show (decIntoPbExt E).symAddr 0 = E.pl.symAddr rustNoAllocShimSym from BitVec.add_zero _]
      exact fnSpecAt_of_abiCallOk_seam hsig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hshim_ok
    · have hcc_eq : c = aapcs64CallConv 2 1 0 0 false := Option.some.inj hcc.symm; subst hcc_eq
      rw [show (decIntoPbExt E).symAddr 1 = E.pl.symAddr rustAllocSym from BitVec.add_zero _]
      exact fnSpecAt_of_abiCallOk_seam hsig (Nat.le_refl _)
        (fun _ => by dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs, aapcs64CallConv, unifiedRdlAllocSpec]; exact Entails.rfl)
        (fun _ _ _ => by dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.readCallConvRets, aapcs64CallConv, unifiedRdlAllocSpec]; exact Entails.rfl)
        (halloc_ok phys slots)
    · have hcc_eq : c = aapcs64CallConv 1 0 0 0 false := Option.some.inj hcc.symm; subst hcc_eq
      rw [show (decIntoPbExt E).symAddr 4 = E.pl.atomAddr dropGlueSortedSet16Atom.id by
        change E.pl.atomAddr dropGlueSortedSet16Atom.id + 0#64 + 0#64 = _; simp only [BitVec.add_zero]]
      exact fnSpecAt_of_abiCallOk_seam hsig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
        (drop_glue_sorted_set16_unified_atom_ok E.Heap E.Block basePtr sets phys slots deallocSN
          hpl.toSpqrDropPlacement hcode_drop hdealloc_ok)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx _ _ _ hCallsEnv
  have hven : ctx ⊢ AtomLiveVeneersLoaded polyDecoderIntoPbAtom decHintsLive E.pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_mono_right _ (decLiveVeneers_of_placement hpl)) (AtomSep.sepConj_elim_right _ _))
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := decFnL2Live) (fnLo := decFnL1Live)
    (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers decFnL1Live
      ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers E.onExit polyDecoderIntoPbAtom
    E.pl ctx spqrPolyDecIntoPb_ccTable spqrPolyDecIntoPb_cc decHintsLive decFnL1Live envCtx
    (max allocSN (32 + deallocSN)) (fun d => decIntoPbStackOf allocSN deallocSN d.sym)
    rfl (fun _ h => h) decFnL1Live_no_tls hcode hven decFnL1Live_atom_ok ?_ ?_
  · intro d hd
    simp only [decHintsLive, spqrPolyDecIntoPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [decIntoPbStackOf] <;> omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [decHintsLive, spqrPolyDecIntoPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have ⟨hweak, hflav, haddr⟩ : E.pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv ∧
        E.pl.resolveTarget desc.target desc.addend = (decIntoPbExt E).symAddr desc.sym := by
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨hweak, ?_⟩; rw [haddr]; rw [hflav] at hsig
    exact hCallsEnv desc.sym desc.ccId calleeCc sig spec hcc hsig hcall

/-! ## 3. Pure, Spatial, & Hoisted Block Helpers -/

private theorem encodeLE_w32 (v : BitVec 32) : Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := rfl
private theorem encodeLE_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
private theorem encodeLE_w128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl
private theorem encodeLE_w8 (v : BitVec 8) : Val.encodeLE .w8 (.int .w8 v) = [v] := rfl

private theorem pt_off_add4 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 4) + 4#64 = base + BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [BitVec.add_assoc, show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

private theorem pair_u64_eq_w128 (addr lo hi : BitVec 64) :
    (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) = ptsTo addr .full (leBytes128 (hi ++ lo)) := by
  rw [leBytes128_pair64]; unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl

private theorem u8_pad7_eq_u64 (addr : BitVec 64) (b : BitVec 8) (pad : List (BitVec 8))
    (w : BitVec 64) (hpad : pad.length = 7) (hw : b :: pad = leBytes64 w) :
    (ptsToU8 addr .full b ∗ ptsTo (addr + 1#64) .full pad) = ptsToU64 addr .full w := by
  unfold ptsToU64 ptsToU8; rw [← hw]; change _ = ptsTo addr .full ([b] ++ pad)
  rw [ptsTo_append (by rw [List.length_singleton, hpad]; decide), List.length_singleton]

private theorem leBytes32_bswap_pt (p : Pt) :
    leBytes32 (ProofLib.V4.bvBswap .w32
      ((BitVec.truncate 32 (BitVec.zeroExtend 64 p.y.value)) |||
        (BitVec.truncate 32 (BitVec.zeroExtend 64 p.x.value) <<< (16 : Nat)))) = Pt.serialize p := by
  have heq : ProofLib.V4.bvBswap .w32
      ((BitVec.truncate 32 (BitVec.zeroExtend 64 p.y.value)) |||
        (BitVec.truncate 32 (BitVec.zeroExtend 64 p.x.value) <<< (16 : Nat))) =
      (Arm64.rev32_64 (((p.y.value.zeroExtend 64 ||| (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32 := by
    unfold ProofLib.V4.bvBswap Arm64.rev32_64; bv_solve
  rw [heq]; exact leBytes32_rev32_orr_eq_pt_serialize p

private theorem bvInsertBits_ptsNeeded_eq (n : Nat) :
    ProofLib.V4.bvInsertBits ProofLib.V4.W.w32.bits ProofLib.V4.W.w32.bits
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n))) 16#64 =
      ((16#32 : BitVec 32) ++ BitVec.ofNat 32 n) := by
  rw [show (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]]
  unfold ProofLib.V4.bvInsertBits; bv_solve

private theorem inner_cap_ule3_false {j n : Nat} (h63 : (j + n + 1) * 4 < 2 ^ 63) :
    (BitVec.ofNat 64 ((j + n + 1) * 4) - BitVec.ofNat 64 (j * 4)).ule 3#64 = false := by
  have hsub : BitVec.ofNat 64 ((j + n + 1) * 4) - BitVec.ofNat 64 (j * 4) = BitVec.ofNat 64 ((n + 1) * 4) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hsub, BitVec.ule_eq_decide]
  exact decide_eq_false (by rw [BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega)

private theorem pack_byte_vec_nil (Block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (1#64 ++ 0#64)) ∗ ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn Block hdrPtr .full [] := by
  rw [← pair_u64_eq_w128]; unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl 0, by decide, by decide, by decide⟩ (by sep_perm)

private theorem pack_byte_vec_pos (Block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hpos : 0 < bs.length)
    (h63 : bs.length < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 bs.length)) ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗ Block bufPtr bs.length) ⊢
      SpqrByteVecOwn Block hdrPtr .full bs := by
  rw [← pair_u64_eq_w128]; unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ bs.length); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show bs.length ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl _, h63, hne, hbuf_bnd⟩ (by sep_perm)

private theorem proto_fold_ok (Block : BitVec 64 → Nat → SepProp)
    (outPtr outerBuf : BitVec 64) (dec : PolyDecoder) (pad7 : List (BitVec 8)) (wTail : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hpts_len16 : dec.pts.length = 16)
    (hne_out : outerBuf ≠ 0#64) (hal8_out : outerBuf.toNat % 8 = 0)
    (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hwTail : (if dec.isComplete then 1#8 else 0#8) :: pad7 = leBytes64 wTail) :
    (ptsTo outPtr .full (leBytes128 (outerBuf ++ 16#64)) ∗
      ptsTo (outPtr + 16#64) .full
        (leBytes128 (((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ++ 16#64)) ∗
      ptsToU64 (outPtr + 32#64) .full wTail ∗
      SpqrByteVecSliceOwn Block outerBuf .full (dec.pts.map fun b => b.vec.flatMap Pt.serialize) ∗
      Block outerBuf 384) ⊢
    ProtoPolyDecoderOwn Block outPtr .full dec.intoPb := by
  have h16 : ptsTo (outPtr + 16#64) .full
        (leBytes128 (((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ++ 16#64)) =
      (ptsToU64 (outPtr + 16#64) .full 16#64 ∗
        ptsToU32 (outPtr + 0x18#64) .full (BitVec.ofNat 32 dec.ptsNeeded) ∗
        ptsToU32 (outPtr + 0x1c#64) .full 16#32) := by
    rw [← pair_u64_eq_w128, show outPtr + 16#64 + 8#64 = outPtr + 0x18#64 by bv_solve]
    congr 1; unfold ptsToU64 ptsToU32
    rw [leBytes64_pair32, ptsTo_append (by simp),
      show (leBytes32 (BitVec.ofNat 32 dec.ptsNeeded)).length = 4 from rfl,
      show outPtr + 0x18#64 + 4#64 = outPtr + 0x1c#64 by bv_solve]
  have ht : ptsToU64 (outPtr + 32#64) .full wTail =
      (ptsToU8 (outPtr + 0x20#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (outPtr + 0x21#64) .full pad7) := by
    rw [← u8_pad7_eq_u64 (outPtr + 0x20#64) _ pad7 wTail hpad7 hwTail, BitVec.add_assoc]; rfl
  rw [← pair_u64_eq_w128, h16, ht]
  unfold ProtoPolyDecoderOwn PolyDecoder.intoPb
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hout_bnd, hpad7⟩ ?_
  have hnested :
      (ptsToU64 outPtr .full 16#64 ∗ ptsToU64 (outPtr + 8#64) .full outerBuf ∗
        ptsToU64 (outPtr + 16#64) .full 16#64 ∗
        SpqrByteVecSliceOwn Block outerBuf .full (dec.pts.map fun b => b.vec.flatMap Pt.serialize) ∗
        Block outerBuf 384) ⊢
      SpqrNestedByteVecOwn Block outPtr .full (dec.pts.map fun b => b.vec.flatMap Pt.serialize) := by
    unfold SpqrNestedByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ 16)
    refine Entails.trans ?_ (sepExists_intro _ outerBuf)
    simp only [List.length_map, hpts_len16, show (16 : Nat) ≠ 0 by decide, ↓reduceIte,
      Nat.sub_self, Nat.zero_mul, show 16 * 24 = 384 from rfl, ptsToUninit_zero, emp_sepConj]
    exact pure_sepConj_intro_left ⟨by omega, Nat.le_refl 16, by decide, hne_out, hal8_out, hbnd_out⟩ (by sep_perm)
  sep_rw [hnested]; sep_perm

private theorem fold_sorted_set_pt (Block : BitVec 64 → Nat → SepProp)
    (ptr srcBuf : BitVec 64) (s : SortedSetPt) (cap : Nat)
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ (ptListLeBytes s.vec).length = s.vec.length * 4 ∧
      s.vec.length ≤ cap ∧ cap < 2 ^ 63 ∧ cap * 4 < 2 ^ 63 ∧
      srcBuf ≠ 0#64 ∧ srcBuf.toNat % 2 = 0 ∧ srcBuf.toNat + cap * 4 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full srcBuf ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
      (if cap = 0 then emp
       else ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap - s.vec.length) * 4) ∗
         Block srcBuf (cap * 4))) ⊢ SortedSetPtOwn Block ptr .full s := by
  have hlen : (ptListLeBytes s.vec).length / 4 = s.vec.length := by rw [ptListLeBytes_length]; omega
  unfold SortedSetPtOwn SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ srcBuf)
  rw [hlen]
  exact pure_sepConj_intro_left hp (by simp only [↓reduceIte]; sep_perm)

private theorem ptsTo_split_31 (addr : BitVec 64) (bs : List (BitVec 8)) (h31 : bs.length = 31) :
    ∃ pad7 : List (BitVec 8), ∃ w40 w48 w56 : BitVec 64, pad7.length = 7 ∧
      ptsTo addr .full bs =
        (ptsTo addr .full pad7 ∗ ptsToU64 (addr + 7#64) .full w40 ∗
          ptsToU64 (addr + 15#64) .full w48 ∗ ptsToU64 (addr + 23#64) .full w56) := by
  have hex64 : ∀ l : List (BitVec 8), l.length = 8 → ∃ w : BitVec 64, l = leBytes64 w := by
    rintro (_ | ⟨b0, r⟩) hl; · simp at hl
    exact leBytes64_u8_pad7 b0 r (by simp at hl; omega)
  let p7 := bs.take 7; let b40 := (bs.drop 7).take 8; let b48 := (bs.drop 15).take 8; let b56 := bs.drop 23
  have hp7 : p7.length = 7 := by simp [p7, h31]
  have hb40 : b40.length = 8 := by simp [b40, h31]
  have hb48 : b48.length = 8 := by simp [b48, h31]
  have hb56 : b56.length = 8 := by simp [b56, h31]
  obtain ⟨w40, hw40⟩ := hex64 b40 hb40; obtain ⟨w48, hw48⟩ := hex64 b48 hb48; obtain ⟨w56, hw56⟩ := hex64 b56 hb56
  refine ⟨p7, w40, w48, w56, hp7, ?_⟩
  have heq : bs = p7 ++ (b40 ++ (b48 ++ b56)) := by
    dsimp only [p7, b40, b48, b56]
    rw [show bs.drop 23 = (bs.drop 15).drop 8 by rw [List.drop_drop], List.take_append_drop 8 (bs.drop 15),
      show bs.drop 15 = (bs.drop 7).drop 8 by rw [List.drop_drop], List.take_append_drop 8 (bs.drop 7),
      List.take_append_drop 7 bs]
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [hp7, hb40, hb48, hb56]), ptsTo_append (by simp [hb40, hb48, hb56]),
    ptsTo_append (by simp [hb48, hb56]), hp7, hb40, hb48, hw40, hw48, hw56]
  simp only [BitVec.add_assoc]; rfl

private abbrev decBlockCtx (E : DecEnv) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := decIntoPbProg; ext := decIntoPbExt E; cfg := { tlsBase := 0#64 }
  onExit := fun o _ => E.onExit o; fn := decFnL2Live; ab := ab; post := post

private abbrev blk (E : DecEnv) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :=
  (decBlockCtx E ab post).wpBlk

private abbrev outerHdr (ab : AllocaId → BitVec 64) (outerBuf : BitVec 64) (k : Nat) : SepProp :=
  ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full outerBuf ∗
    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 k)

private abbrev innerScratch (ab : AllocaId → BitVec 64) (w40 w48 w56 : BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 40#64) .full w40 ∗ ptsToU64 (ab 0 + 48#64) .full w48 ∗
    ptsToU64 (ab 0 + 56#64) .full w56

private abbrev blk3Args (ab : AllocaId → BitVec 64) (selfPtr outPtr : BitVec 64) (k : Nat) : List Val :=
  [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 24#64, .int .w64 (ab 0 + 64#64),
   .int .w64 (BitVec.ofNat 64 k), .int .w64 1#64]

/-! ## 4. Hoisted MidProg Loop & Epilogue Proofs -/

variable {E : DecEnv} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}

private theorem ext_has_shim (E : DecEnv) : (decIntoPbExt E).calls 0 1 noAllocShimV4Spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem ext_has_alloc (E : DecEnv) (phys slots : Nat) :
    (decIntoPbExt E).calls 1 2 (allocV4Spec E phys slots) :=
  Or.inr (Or.inl ⟨rfl, rfl, phys, slots, rfl⟩)

private theorem ext_has_drop16 (E : DecEnv) (basePtr : BitVec 64) (sets : List SortedSetPt) (phys slots : Nat) :
    (decIntoPbExt E).calls 4 4 (drop16V4Spec E basePtr sets phys slots) :=
  Or.inr (Or.inr ⟨rfl, rfl, basePtr, sets, phys, slots, rfl⟩)

private theorem inner_pt_loop_ok (selfPtr outPtr srcBuf innerBuf : BitVec 64) (k : Nat) :
    ∀ (rest : List Pt) (p : Pt) (j : Nat) (R : SepProp),
      (j + rest.length + 1) * 4 < 2 ^ 63 → srcBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      ((innerScratch ab (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) innerBuf (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
        ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: rest).flatMap Pt.serialize) ∗ R) ⊢
        blk E ab post 11 (blk3Args ab selfPtr outPtr k)) →
      ((innerScratch ab (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) innerBuf (BitVec.ofNat 64 (j * 4)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest.length + 1) * 4) ∗ R) ⊢
        blk E ab post 6 [.int .w64 innerBuf, .int .w64 (BitVec.ofNat 64 (j * 4)), .int .w64 selfPtr, .int .w64 outPtr,
           .int .w64 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64), .int .w64 24#64, .int .w64 (ab 0 + 64#64),
           .int .w64 (BitVec.ofNat 64 k), .int .w64 1#64, .int .w64 (BitVec.ofNat 64 (rest.length + 1))]) := by
  intro rest; induction rest with
  | nil =>
    intro p j R h63 hsrc hdst hcont
    have hpt_split : ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes [p]) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value) := by
      rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]; unfold ptsToU16; rw [ptsTo_append (by simp)]; rfl
    rw [hpt_split]; dsimp only [innerScratch]; prog_steps_block
    simp only [inner_cap_ule3_false h63, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; prog_steps_block
    refine Entails.trans ?_ hcont; rw [hpt_split]
    simp only [List.length_nil, Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) by
        rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add],
      encodeLE_w64, encodeLE_w32, leBytes32_bswap_pt]
    unfold innerScratch ptsToU64; sep_perm
  | cons p' rest' ih =>
    intro p j R h63 hsrc hdst hcont
    have hpt_split : ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: p' :: rest')) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
          ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full (ptListLeBytes (p' :: rest'))) := by
      rw [ptListLeBytes_cons, ptsTo_append (by
          simp only [List.length_append, ptListLeBytes_length, List.length_cons] at h63 ⊢
          rw [show (leBytes16 p.x.value).length = 2 from rfl, show (leBytes16 p.y.value).length = 2 from rfl]; omega),
        show (leBytes16 p.x.value ++ leBytes16 p.y.value).length = 4 from rfl, pt_off_add4, ← sepConj_assoc]
      congr 1; unfold ptsToU16; rw [ptsTo_append (by simp)]; rfl
    have hdst_split : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) (((p' :: rest').length + 1) * 4) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) 4 ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) ((rest'.length + 1) * 4)) := by
      rw [show ((p' :: rest').length + 1) * 4 = 4 + (rest'.length + 1) * 4 by simp; omega,
        ptsToUninit_add (by simp at h63; omega), pt_off_add4]
    have hloop_cont : (BitVec.ofNat 64 ((p' :: rest').length + 1) != 1#64) = true := by
      apply bne_iff_ne.mpr; intro heq
      have htn := congrArg BitVec.toNat heq; simp only [List.length_cons, BitVec.toNat_ofNat] at h63 htn; omega
    rw [hpt_split, hdst_split]; dsimp only [innerScratch]; prog_steps_block
    simp only [inner_cap_ule3_false h63, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; simp only [hloop_cont, ↓reduceIte]
    have htot_eq : (j + 1 + rest'.length + 1) * 4 = (j + (p' :: rest').length + 1) * 4 := by simp; omega
    rw [show BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) by rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add],
      show srcBuf + BitVec.ofNat 64 (j * 4) + 6#64 = srcBuf + BitVec.ofNat 64 ((j + 1) * 4) + 2#64 by rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]; bv_solve,
      show BitVec.ofNat 64 ((p' :: rest').length + 1) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [List.length_cons, BitVec.toNat_ofNat] at h63 ⊢; omega]
    refine Entails.trans ?_ (ih p' (j + 1)
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗ R)
        (by rw [htot_eq]; exact h63) (by rw [htot_eq]; exact hsrc) (by rw [htot_eq]; exact hdst) ?_)
    · rw [htot_eq]; simp only [encodeLE_w64, encodeLE_w32, leBytes32_bswap_pt]; unfold innerScratch ptsToU64; sep_perm
    · refine Entails.trans ?_ hcont
      have hser_split : ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: p' :: rest').flatMap Pt.serialize) =
          (ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full p.serialize ∗
            ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full ((p' :: rest').flatMap Pt.serialize)) := by
        rw [List.flatMap_cons, ptsTo_append (by rw [ptSerialize_length, flatMap_ptSerialize_length]; simp at h63 ⊢; omega),
          ptSerialize_length, pt_off_add4]
      rw [htot_eq, hpt_split, hser_split]; sep_perm

private theorem block11_push_ok (selfPtr outPtr outerBuf vCap vPtr vLen : BitVec 64)
    (k : Nat) (R : SepProp) (hk : k < 16)
    (hcont :
      (outerHdr ab outerBuf (k + 1) ∗ innerScratch ab vCap vPtr vLen ∗
        ptsTo (outerBuf + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (vPtr ++ vCap)) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (k * 24) + 16#64) .full vLen ∗ R) ⊢
      (if k + 1 = 16 then blk E ab post 13 [.int .w64 selfPtr, .int .w64 outPtr]
       else blk E ab post 3 (blk3Args ab selfPtr outPtr (k + 1)))) :
    (outerHdr ab outerBuf k ∗ innerScratch ab vCap vPtr vLen ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗ R) ⊢
    blk E ab post 11 (blk3Args ab selfPtr outPtr k) := by
  have hk_ne16 : (BitVec.ofNat 64 k != 16#64) = true := by simp only [bne, k_ne_16_of_lt hk, Bool.not_false]
  have hjoin40 : (ptsToU64 (ab 0 + 40#64) .full vCap ∗ ptsToU64 (ab 0 + 48#64) .full vPtr) =
      ptsTo (ab 0 + 40#64) .full (leBytes128 (vPtr ++ vCap)) := by rw [← pair_u64_eq_w128, BitVec.add_assoc]; rfl
  have hsplit_slot : ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 =
      (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 16 ∗ ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24) + 16#64) 8) := by
    rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
  dsimp only [outerHdr, innerScratch]; prog_steps_block; simp only [hk_ne16, ↓reduceIte]
  sep_rw [Entails.of_eq hjoin40]; rw [hsplit_slot]
  prog_steps_block; rw [k_succ_eq]
  by_cases h16 : k + 1 = 16
  · simp only [h16, ↓reduceIte] at hcont ⊢
    refine Entails.trans ?_ hcont; rw [← hjoin40]; simp only [encodeLE_w64]; unfold outerHdr innerScratch ptsToU64; sep_perm
  · simp only [h16, ↓reduceIte] at hcont
    simp only [k_ne_16_of_lt (by omega : k + 1 < 16), Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ hcont; rw [← hjoin40]; simp only [encodeLE_w64]; unfold outerHdr innerScratch ptsToU64; sep_perm

private theorem one_bucket_ok (selfPtr outPtr outerBuf : BitVec 64)
    (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64)
    (s : SortedSetPt) (k phys slots : Nat) (w40 w48 w56 : BitVec 64) (R : SepProp)
    (hk : k < 16) (hmax : s.vec.length * 4 ≤ E.maxReq)
    (hphys : (if s.vec.length * 4 = 0 then 0 else E.allocPhys (s.vec.length * 4)) ≤ phys)
    (hslots : (if s.vec.length * 4 = 0 then 0 else E.allocSlots (s.vec.length * 4)) ≤ slots)
    (hcont : ∀ w40' w48' w56' : BitVec 64,
      (outerHdr ab outerBuf (k + 1) ∗ innerScratch ab w40' w48' w56' ∗
        SortedSetPtOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
        SpqrByteVecOwn E.Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (s.vec.flatMap Pt.serialize) ∗
        E.Heap (phys - (if s.vec.length * 4 = 0 then 0 else E.allocPhys (s.vec.length * 4)))
          (slots - (if s.vec.length * 4 = 0 then 0 else E.allocSlots (s.vec.length * 4))) ∗ R) ⊢
      (if k + 1 = 16 then blk E ab post 13 [.int .w64 selfPtr, .int .w64 outPtr]
       else blk E ab post 3 (blk3Args ab selfPtr outPtr (k + 1)))) :
    (outerHdr ab outerBuf k ∗ innerScratch ab w40 w48 w56 ∗
      SortedSetPtOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗ E.Heap phys slots ∗ R) ⊢
    blk E ab post 3 (blk3Args ab selfPtr outPtr k) := by
  refine Entails.trans (by sep_perm :
      _ ⊢ SortedSetPtOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
        (outerHdr ab outerBuf k ∗ innerScratch ab w40 w48 w56 ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗ E.Heap phys slots ∗ R)) ?_
  unfold SortedSetPtOwn SpqrFlatVecOwn
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap_s => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun srcBuf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left ?_
  rintro ⟨hhdr, hdiv, hle_cap, hcap63, hreq63, hne_src, hal_src, hbnd_src⟩
  have hlen_eq : (ptListLeBytes s.vec).length / 4 = s.vec.length := by rw [ptListLeBytes_length]; omega
  rw [hlen_eq] at hdiv hle_cap ⊢
  have hs_fold := fold_sorted_set_pt E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) srcBuf s cap_s
    ⟨hhdr, hdiv, hle_cap, hcap63, hreq63, hne_src, hal_src, hbnd_src⟩
  dsimp only [innerScratch]
  cases hs : s.vec with
  | nil =>
    simp only [hs, List.length_nil, Nat.zero_mul, ↓reduceIte, Nat.sub_zero, List.flatMap_nil] at hphys hslots hcont hle_cap hs_fold ⊢
    rw [show srcBuf + BitVec.ofNat 64 0 = srcBuf from BitVec.add_zero _] at hs_fold
    prog_steps_block; prog_steps_block
    let R_s : SepProp := ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
      ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 8#64) .full srcBuf ∗
      ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 16#64) .full 0#64 ∗
      (if cap_s = 0 then emp else ptsTo srcBuf .full (ptListLeBytes []) ∗
        ptsToUninit srcBuf (cap_s * 4) ∗ E.Block srcBuf (cap_s * 4))
    refine Entails.trans ?_
      (block11_push_ok selfPtr outPtr outerBuf 0#64 1#64 0#64 k (R_s ∗ E.Heap phys slots ∗ R) hk ?_)
    · simp only [encodeLE_w64, show (0#64 : BitVec 64) <<< 2 = 0#64 from rfl]
      dsimp only [R_s]; unfold innerScratch ptsToU64; sep_perm
    · refine Entails.trans ?_ (hcont 0#64 1#64 0#64)
      sep_rw [pack_byte_vec_nil E.Block (outerBuf + BitVec.ofNat 64 (k * 24)) (outer_slot_bnd24 hbnd_out hk)]
      dsimp only [R_s]; sep_rw [hs_fold]; sep_perm
  | cons p0 rest0 =>
    have hcap_ne : cap_s ≠ 0 := by rw [hs, List.length_cons] at hle_cap; omega
    have h4_63 : (p0 :: rest0).length * 4 < 2 ^ 63 := by rw [hs] at hle_cap; omega
    have hlen_ne0 : (BitVec.ofNat 64 (p0 :: rest0).length == 0#64) = false := by
      apply beq_eq_false_iff_ne.mpr; intro heq
      have htn := congrArg BitVec.toNat heq; simp only [List.length_cons, BitVec.toNat_ofNat] at h4_63 htn; omega
    simp only [hs, hcap_ne, show (p0 :: rest0).length * 4 ≠ 0 by simp, ↓reduceIte] at hphys hslots hcont hs_fold ⊢
    prog_steps_block; simp only [hlen_ne0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; prog_ext_call! (ext_has_shim E) => _; prog_steps_block
    rw [bv_lsl2_eq h4_63]
    prog_ext_call! (ext_has_alloc E phys slots) => innerBuf
    · simp only [bv_lsl2_toNat h4_63, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact ⟨by simp; omega, by rw [← hs]; exact hmax, by decide, by simp; omega, hphys, hslots⟩
    · dsimp only [unifiedRdlAllocSpec]
      rw [bv_lsl2_toNat h4_63, sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left ?_; rintro ⟨hne_in, _, _, hbnd_in⟩
      prog_steps_block; simp only [beq_eq_false_iff_ne.mpr hne_in, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      let R_src : SepProp := ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 8#64) .full srcBuf ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (p0 :: rest0).length) ∗
        ptsToUninit (srcBuf + BitVec.ofNat 64 ((p0 :: rest0).length * 4)) ((cap_s - (p0 :: rest0).length) * 4) ∗ E.Block srcBuf (cap_s * 4)
      let R_rem : SepProp := E.Block innerBuf ((p0 :: rest0).length * 4) ∗
        E.Heap (phys - E.allocPhys ((p0 :: rest0).length * 4)) (slots - E.allocSlots ((p0 :: rest0).length * 4)) ∗ R
      have hinner := inner_pt_loop_ok (E := E) (ab := ab) (post := post) selfPtr outPtr srcBuf innerBuf k rest0 p0 0
        (outerHdr ab outerBuf k ∗ R_src ∗ ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗ R_rem)
        (by simp at h4_63; omega) (by rw [hs, List.length_cons] at hle_cap; omega) (by simp at hbnd_in; omega)
      simp only [Nat.zero_mul, BitVec.add_zero, Nat.zero_add, show rest0.length + 1 = (p0 :: rest0).length from rfl] at hinner
      refine Entails.trans ?_ (hinner ?_)
      · simp only [encodeLE_w64]; dsimp only [R_src, R_rem]; unfold innerScratch ptsToU64; sep_perm
      · refine Entails.trans (by sep_perm) (block11_push_ok selfPtr outPtr outerBuf
            (BitVec.ofNat 64 ((p0 :: rest0).length * 4)) innerBuf (BitVec.ofNat 64 ((p0 :: rest0).length * 4)) k
            (R_src ∗ ptsTo srcBuf .full (ptListLeBytes (p0 :: rest0)) ∗
              ptsTo innerBuf .full ((p0 :: rest0).flatMap Pt.serialize) ∗ R_rem) hk ?_)
        refine Entails.trans ?_ (hcont (BitVec.ofNat 64 ((p0 :: rest0).length * 4)) innerBuf (BitVec.ofNat 64 ((p0 :: rest0).length * 4)))
        have hbv := pack_byte_vec_pos E.Block (outerBuf + BitVec.ofNat 64 (k * 24)) innerBuf
          ((p0 :: rest0).flatMap Pt.serialize) (outer_slot_bnd24 hbnd_out hk)
          (by rw [flatMap_ptSerialize_length]; simp) (by rw [flatMap_ptSerialize_length]; exact h4_63)
          hne_in (by rw [flatMap_ptSerialize_length]; exact hbnd_in)
        rw [flatMap_ptSerialize_length] at hbv; dsimp only [R_src, R_rem]; sep_rw [hbv, hs_fold]; sep_perm

private theorem outer_bucket_loop_ok (selfPtr outPtr outerBuf : BitVec 64)
    (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64) :
    ∀ (rest : List SortedSetPt) (s : SortedSetPt) (k phys slots : Nat)
      (w40 w48 w56 : BitVec 64) (R : SepProp),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (s :: rest), b.vec.length * 4 ≤ E.maxReq) →
      intoPbCostGen E.allocPhys (decIntoPbReqs (s :: rest)) ≤ phys →
      intoPbCostGen E.allocSlots (decIntoPbReqs (s :: rest)) ≤ slots →
      (∀ w40' w48' w56' : BitVec 64,
        (outerHdr ab outerBuf 16 ∗ innerScratch ab w40' w48' w56' ∗
          SortedSetSliceOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
          SpqrByteVecSliceOwn E.Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
            ((s :: rest).map fun b => b.vec.flatMap Pt.serialize) ∗
          E.Heap (phys - intoPbCostGen E.allocPhys (decIntoPbReqs (s :: rest)))
            (slots - intoPbCostGen E.allocSlots (decIntoPbReqs (s :: rest))) ∗ R) ⊢
        blk E ab post 13 [.int .w64 selfPtr, .int .w64 outPtr]) →
      (outerHdr ab outerBuf k ∗ innerScratch ab w40 w48 w56 ∗
        SortedSetSliceOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
        E.Heap phys slots ∗ R) ⊢
      blk E ab post 3 (blk3Args ab selfPtr outPtr k) := by
  intro rest
  induction rest with
  | nil =>
    intro s k phys slots w40 w48 w56 R hk16 hmax hphys hslots hcont
    have hcostP : intoPbCostGen E.allocPhys (decIntoPbReqs [s]) =
        (if s.vec.length * 4 = 0 then 0 else E.allocPhys (s.vec.length * 4)) := by simp [decIntoPbReqs, intoPbCostGen]
    have hcostS : intoPbCostGen E.allocSlots (decIntoPbReqs [s]) =
        (if s.vec.length * 4 = 0 then 0 else E.allocSlots (s.vec.length * 4)) := by simp [decIntoPbReqs, intoPbCostGen]
    refine Entails.trans ?_ (one_bucket_ok selfPtr outPtr outerBuf hbnd_out s k phys slots w40 w48 w56 R
        (by simp at hk16; omega) (hmax s (by simp)) (by rw [← hcostP]; exact hphys) (by rw [← hcostS]; exact hslots) ?_)
    · simp only [SortedSetSliceOwn, List.length_nil, Nat.zero_add, Nat.one_mul, AtomSep.sepConj_emp]; sep_perm
    · intro w40' w48' w56'
      simp only [show k + 1 = 16 by simp at hk16; omega, ↓reduceIte, ← hcostP, ← hcostS]
      refine Entails.trans ?_ (hcont w40' w48' w56')
      simp only [SortedSetSliceOwn, List.map_cons, List.map_nil, SpqrByteVecSliceOwn, AtomSep.sepConj_emp]; sep_perm
  | cons s' rest' ih =>
    intro s k phys slots w40 w48 w56 R hk16 hmax hphys hslots hcont
    have hcostP : intoPbCostGen E.allocPhys (decIntoPbReqs (s :: s' :: rest')) =
        (if s.vec.length * 4 = 0 then 0 else E.allocPhys (s.vec.length * 4)) +
          intoPbCostGen E.allocPhys (decIntoPbReqs (s' :: rest')) := by simp [decIntoPbReqs, intoPbCostGen]
    have hcostS : intoPbCostGen E.allocSlots (decIntoPbReqs (s :: s' :: rest')) =
        (if s.vec.length * 4 = 0 then 0 else E.allocSlots (s.vec.length * 4)) +
          intoPbCostGen E.allocSlots (decIntoPbReqs (s' :: rest')) := by simp [decIntoPbReqs, intoPbCostGen]
    refine Entails.trans ?_ (one_bucket_ok selfPtr outPtr outerBuf hbnd_out s k phys slots w40 w48 w56
        (SortedSetSliceOwn E.Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ R)
        (by simp at hk16; omega) (hmax s (by simp)) (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    · rw [outer_split24 hbnd_out hk16]
      simp only [SortedSetSliceOwn, slot_off24_next, List.length_cons]; sep_perm
    · intro w40' w48' w56'
      simp only [show k + 1 ≠ 16 by simp at hk16; omega, ↓reduceIte]
      refine Entails.trans (by sep_perm) (ih s' (k + 1)
          (phys - (if s.vec.length * 4 = 0 then 0 else E.allocPhys (s.vec.length * 4)))
          (slots - (if s.vec.length * 4 = 0 then 0 else E.allocSlots (s.vec.length * 4)))
          w40' w48' w56'
          (SortedSetPtOwn E.Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
            SpqrByteVecOwn E.Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (s.vec.flatMap Pt.serialize) ∗ R)
          (by simp at hk16; omega) (fun b hb => hmax b (by simp [hb]))
          (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
      intro w40'' w48'' w56''
      refine Entails.trans ?_ (hcont w40'' w48'' w56'')
      rw [hcostP, hcostS]; simp only [SortedSetSliceOwn, List.map_cons, SpqrByteVecSliceOwn, slot_off24_next, Nat.sub_sub]
      sep_perm

private theorem epilogue_ok (outPtr selfPtr outerBuf : BitVec 64) (dec : PolyDecoder)
    (physEnd slotsEnd : Nat) (w40 w48 w56 : BitVec 64) (pad7 decPad : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x28 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 400 ≤ 2 ^ 64)
    (hpts_len16 : dec.pts.length = 16) (hpad7 : pad7.length = 7) (hdecPad7 : decPad.length = 7)
    (hne_out : outerBuf ≠ 0#64) (hal8_out : outerBuf.toNat % 8 = 0) (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64) :
    (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ outerHdr ab outerBuf 16 ∗
      ptsToU64 (ab 0 + 24#64) .full ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ∗
      ptsToU8 (ab 0 + 32#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (ab 0 + 33#64) .full pad7 ∗ innerScratch ab w40 w48 w56 ∗
      ptsToUninit outPtr 0x28 ∗ SortedSetSliceOwn E.Block selfPtr .full dec.pts ∗
      ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (selfPtr + 0x189#64) .full decPad ∗
      SpqrByteVecSliceOwn E.Block outerBuf .full (dec.pts.map fun b => b.vec.flatMap Pt.serialize) ∗
      E.Block outerBuf 384 ∗ E.Heap physEnd slotsEnd) ⊢
    blk E ab (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep decIntoPbMidFn.fn.allocas ab ∗
          ⌜rets = []⌝ ∗ ProtoPolyDecoderOwn E.Block outPtr .full dec.intoPb ∗
          ptsToUninit selfPtr 0x190 ∗ E.Heap physEnd slotsEnd)) 13 [.int .w64 selfPtr, .int .w64 outPtr] := by
  let isCompByte : BitVec 8 := if dec.isComplete then 1#8 else 0#8
  let q0Val : BitVec 128 := outerBuf ++ 16#64
  let q1Val : BitVec 128 := ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ++ 16#64
  obtain ⟨wTail, hwTail⟩ := leBytes64_u8_pad7 isCompByte pad7 hpad7
  have hjoin16 : (ptsToU64 (ab 0 + 16#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 24#64) .full ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded)) =
      ptsTo (ab 0 + 16#64) .full (leBytes128 q1Val) := by rw [← pair_u64_eq_w128, BitVec.add_assoc]; rfl
  have hsp_tail8 : (ptsToU8 (ab 0 + 32#64) .full isCompByte ∗ ptsTo (ab 0 + 33#64) .full pad7) =
      ptsToU64 (ab 0 + 32#64) .full wTail := by
    rw [← u8_pad7_eq_u64 (ab 0 + 32#64) isCompByte pad7 wTail hpad7 hwTail, BitVec.add_assoc]; rfl
  have hout_split : ptsToUninit outPtr 0x28 =
      (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16 ∗ ptsToUninit (outPtr + 32#64) 8) := by
    rw [show (0x28 : Nat) = 16 + 24 from rfl, ptsToUninit_add (by decide),
      show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  dsimp only [outerHdr, innerScratch]
  sep_rw [Entails.of_eq (pair_u64_eq_w128 (ab 0) 16#64 outerBuf), Entails.of_eq hjoin16, Entails.of_eq hsp_tail8]
  rw [hout_split]
  prog_steps_block
  prog_ext_call! (ext_has_drop16 E selfPtr dec.pts physEnd slotsEnd) => _
  · exact ⟨rfl, by omega, hpts_len16⟩
  · prog_steps_block
    simp only [encodeLE_w64, encodeLE_w128]
    let R_ab : SepProp := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (leBytes128 q0Val) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q1Val) ∗ ptsToU64 (ab 0 + 32#64) .full wTail ∗ innerScratch ab w40 w48 w56
    let R_self : SepProp := ptsToUninit selfPtr 384 ∗ ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗ ptsTo (selfPtr + 0x189#64) .full decPad
    have hab_rec : R_ab ⊢ |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep decIntoPbMidFn.fn.allocas ab := by
      dsimp only [R_ab, innerScratch]; prog_reclaim
    have hself_rec : R_self ⊢ |==> ptsToUninit selfPtr 0x190 := by
      dsimp only [R_self]; obtain ⟨wDecTail, hwDecTail⟩ := leBytes64_u8_pad7 isCompByte decPad hdecPad7
      rw [show (ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗ ptsTo (selfPtr + 0x189#64) .full decPad) =
          ptsToU64 (selfPtr + 0x188#64) .full wDecTail by
        rw [← u8_pad7_eq_u64 (selfPtr + 0x188#64) isCompByte decPad wDecTail hdecPad7 hwDecTail, BitVec.add_assoc]; rfl,
        show (ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToU64 (selfPtr + 0x188#64) .full wDecTail) =
          ptsTo (selfPtr + 0x180#64) .full (leBytes128 (wDecTail ++ BitVec.ofNat 64 dec.ptsNeeded)) by
        rw [← pair_u64_eq_w128, BitVec.add_assoc]; rfl]
      refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _))
        (Entails.trans (sepConj_mono_left _ (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      rw [show (leBytes128 (wDecTail ++ BitVec.ofNat 64 dec.ptsNeeded)).length = 16 from rfl,
        show ptsToUninit selfPtr 0x190 = (ptsToUninit selfPtr 384 ∗ ptsToUninit (selfPtr + 0x180#64) 16) from
          ptsToUninit_add (by decide : 384 + 16 ≤ 2 ^ 64)]; exact Entails.rfl
    have hboth : (R_ab ∗ R_self ∗ (ProtoPolyDecoderOwn E.Block outPtr .full dec.intoPb ∗ E.Heap physEnd slotsEnd)) ⊢
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep decIntoPbMidFn.fn.allocas ab ∗
          ⌜True⌝ ∗ ProtoPolyDecoderOwn E.Block outPtr .full dec.intoPb ∗ ptsToUninit selfPtr 0x190 ∗ E.Heap physEnd slotsEnd) :=
      Entails.trans (sepConj_mono_left _ hab_rec) (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hself_rec))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_intro _)))
          (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
            (Entails.trans (bupd_sepConj _ _)
              (bupd_mono (sepConj_mono_right _ (pure_sepConj_intro_left trivial (by sep_perm))))))))
    refine Entails.trans ?_ hboth
    sep_rw [proto_fold_ok E.Block outPtr outerBuf dec pad7 wTail hout_bnd hpts_len16 hne_out hal8_out hbnd_out hpad7 hwTail]
    dsimp only [R_ab, R_self]; unfold innerScratch ptsToU64; sep_perm

private theorem dec_into_pb_wp (E : DecEnv) (outPtr selfPtr : BitVec 64) (dec : PolyDecoder)
    (physAvail slotsAvail : Nat) (h384 : 384 ≤ E.maxReq) :
    (⌜outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ (∀ s ∈ dec.pts, s.vec.length * 4 ≤ E.maxReq) ∧
      E.allocPhys 384 + intoPbCostGen E.allocPhys (decIntoPbReqs dec.pts) ≤ physAvail ∧
      E.allocSlots 384 + intoPbCostGen E.allocSlots (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn E.Block selfPtr .full dec ∗ E.Heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased decIntoPbProg (decIntoPbExt E) { tlsBase := 0#64 } (fun o _ => E.onExit o)
      6 0 [.int .w64 outPtr, .int .w64 selfPtr]
      (fun rets => ⌜rets = []⌝ ∗ ProtoPolyDecoderOwn E.Block outPtr .full dec.intoPb ∗ ptsToUninit selfPtr 0x190 ∗
        E.Heap (physAvail - (E.allocPhys 384 + intoPbCostGen E.allocPhys (decIntoPbReqs dec.pts)))
          (slotsAvail - (E.allocSlots 384 + intoPbCostGen E.allocSlots (decIntoPbReqs dec.pts)))) := by
  refine AtomSep.pure_sepConj_elim_left ?_; rintro ⟨hout_bnd, hmax, hphys, hslots⟩
  unfold PolyDecoderOwn
  rw [AtomSep.sepConj_comm (ptsToUninit outPtr 0x28), AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun decPad => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left ?_; rintro ⟨hself_bnd, hpts_len16, _, hdecPad7⟩
  let isCompByte : BitVec 8 := if dec.isComplete then 1#8 else 0#8
  change (SortedSetSliceOwn E.Block selfPtr .full dec.pts ∗ ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗ ptsTo (selfPtr + 0x189#64) .full decPad) ∗
    E.Heap physAvail slotsAvail ∗ ptsToUninit outPtr 0x28 ⊢ _
  prog_inline; intro ab _hab
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 1, 31]
  prog_steps_block
  let F0 : SepProp := SortedSetSliceOwn E.Block selfPtr .full dec.pts ∗
    ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
    ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗ ptsTo (selfPtr + 0x189#64) .full decPad ∗
    E.Heap physAvail slotsAvail ∗ ptsToUninit outPtr 0x28 ∗ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
    ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 1
  refine Entails.trans (by dsimp only [F0]; sep_perm : _ ⊢ ptsToUninit (ab 0 + 33#64) 31 ∗ F0) ?_
  refine ProofLib.Core.V5.wpProgOps_call_materialize_uninit (A := arm64V4Arch) (lm := .erased) (ab 0 + 33#64) 31 fun bs31 hbs31 => ?_
  obtain ⟨pad7, w40, w48, w56, hpad7, hbs31_split⟩ := ptsTo_split_31 (ab 0 + 33#64) bs31 hbs31
  simp only [BitVec.add_assoc] at hbs31_split
  change (ptsTo (ab 0 + 33#64) .full bs31 ∗ F0) ⊢ _; rw [hbs31_split]
  refine ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (lm := .erased) (spec := noAllocShimV4Spec) rfl
      (ext_has_shim E) (F := ptsTo (ab 0 + 33#64) .full pad7 ∗ innerScratch ab w40 w48 w56 ∗ F0) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    dsimp only [noAllocShimV4Spec, mkV4GprSpec, ProofLib.V4.envGetList, List.map, ProofLib.Arm64.V4.Bridges.matchGprList, innerScratch]; sep_perm
  intro rets; change (_ ∗ _) ⊢ _
  dsimp only [noAllocShimV4Spec, mkV4GprSpec, ProofLib.V4.envGetList, List.map, ProofLib.Arm64.V4.Bridges.matchGprList, F0]
  rcases rets with _ | ⟨_, _⟩
  swap; · exact AtomSep.pure_sepConj_elim_left False.elim
  dsimp only [List.reverse_nil, List.nil_append]
  prog_steps_block
  prog_ext_call! (ext_has_alloc E physAvail slotsAvail) => outerBuf
  · simp only [show (384#64 : BitVec 64).toNat = 384 from rfl,
      show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩
  · dsimp only [unifiedRdlAllocSpec]
    rw [show (384#64 : BitVec 64).toNat = 384 from rfl, sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left ?_; rintro ⟨hne_out, hal16_out, _, hbnd_out⟩
    prog_steps_block; simp only [beq_eq_false_iff_ne.mpr hne_out, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    obtain ⟨s0, rest15, hpts_cons⟩ : ∃ s0 rest15, dec.pts = s0 :: rest15 := by
      cases h : dec.pts with | nil => simp [h] at hpts_len16 | cons x xs => exact ⟨x, xs, rfl⟩
    let physEnd := physAvail - (E.allocPhys 384 + intoPbCostGen E.allocPhys (decIntoPbReqs dec.pts))
    let slotsEnd := slotsAvail - (E.allocSlots 384 + intoPbCostGen E.allocSlots (decIntoPbReqs dec.pts))
    let R_fixed : SepProp := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 24#64) .full ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ∗
      ptsToU8 (ab 0 + 32#64) .full isCompByte ∗ ptsTo (ab 0 + 33#64) .full pad7 ∗
      ptsToUninit outPtr 0x28 ∗ ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗ ptsTo (selfPtr + 0x189#64) .full decPad ∗ E.Block outerBuf 384
    refine Entails.trans ?_ (outer_bucket_loop_ok (E := E) (ab := ab)
        (post := fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep decIntoPbMidFn.fn.allocas ab ∗
            ⌜rets = []⌝ ∗ ProtoPolyDecoderOwn E.Block outPtr .full dec.intoPb ∗ ptsToUninit selfPtr 0x190 ∗ E.Heap physEnd slotsEnd))
        selfPtr outPtr outerBuf hbnd_out rest15 s0 0 (physAvail - E.allocPhys 384) (slotsAvail - E.allocSlots 384)
        w40 w48 w56 R_fixed (by rw [hpts_cons, List.length_cons] at hpts_len16; omega) (by rwa [← hpts_cons])
        (by rw [← hpts_cons]; omega) (by rw [← hpts_cons]; omega) ?_)
    · rw [bvInsertBits_ptsNeeded_eq]
      simp only [Nat.zero_mul, BitVec.add_zero, show (rest15.length + 1) * 24 = 384 by rw [hpts_cons, List.length_cons] at hpts_len16; omega,
        encodeLE_w64, encodeLE_w8, ← hpts_cons]
      dsimp only [R_fixed]; unfold outerHdr innerScratch ptsToU64 ptsToU8; sep_perm
    · intro w40' w48' w56'
      rw [← hpts_cons]; simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub]
      refine Entails.trans ?_ (epilogue_ok (E := E) (ab := ab) outPtr selfPtr outerBuf dec physEnd slotsEnd
          w40' w48' w56' pad7 decPad hout_bnd hself_bnd hpts_len16 hpad7 hdecPad7 hne_out (by omega) hbnd_out)
      dsimp only [R_fixed, isCompByte, physEnd, slotsEnd]; sep_perm

end V5Proof

/-! ## 5. Exported Atom-Level `AbiCallOk` Theorems -/

public section

/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  let E : DecEnv := ⟨onExit, pl, Heap, Block, maxReq, allocPhys, allocSlots⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 6)
    (abiSpec := polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
      outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN)
    (decIntoPb_linked E allocSN deallocSN hpl hcode hcode_drop hshim_ok halloc_ok hdealloc_ok)
    (show (decIntoPbExt E).callConvs.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) from rfl)
    (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] => (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
          outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN).pre
          { (default : AtomSep.MachineRegs) with x0 := a0, x1 := a1 }
      | _ => ⌜False⌝)
    (fun _ _ => (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
      outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN).post default default)
    (fun _ => by dsimp only [polyDecoderIntoPbUnifiedSpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [polyDecoderIntoPbUnifiedSpec]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  dsimp only [List.map, polyDecoderIntoPbUnifiedSpec]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.pure_sepConj_elim_left ?_)
  rintro ⟨rfl, rfl, hrest⟩
  refine Entails.trans (AtomSep.pure_sepConj_intro_left hrest Entails.rfl)
    (Entails.trans (dec_into_pb_wp E a0 a1 dec physAvail slotsAvail h384)
      (ProofLib.Core.V5.wpProgCall_mono arm64V4Arch .erased _ _ _ _ fun rets => ?_))
  refine AtomSep.pure_sepConj_elim_left ?_
  rintro rfl; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact Entails.rfl

/-- `AllocIface`-parameterized `PolyDecoder::into_pb` contract. -/
theorem poly_decoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_decoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_decoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyDecoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end

end LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb
