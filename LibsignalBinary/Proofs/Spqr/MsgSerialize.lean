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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5MsgSerDecomp

/-!
# SPQR v1.6.0 `Message::serialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgSerialize`)

Proves `0-sorry` `AbiCallOk` contracts in `LibsignalBinary` for **EXPORT**
`spqrMessageSerializeSym` (`Message::serialize`, `spqrMessageSerializeAtom`) via `ProofLib.Arm64.V5`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.MsgSerialize

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit sepExists_intro sepExists_elim
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add
  ptsTo_uninit_of_full affine_elim bupd_mono CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec doReserveGrowSpec rawVecGrowCapGen)
open CryptoVerification.LibsignalSpqrV1 (Chunk Message MessageType spqrPolyApi
  encode_chunk encodeVarint)
open LibsignalBinary.Proofs.Spqr.Defs (spqrMessageSerializeSym SpqrByteVecOwn ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom spqrDoReserveAtom
  ptsToU64_pair_eq spqr_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgVarint (spqrEncodeVarintAtom SpqrMsgVecCapOwn
  spqrEncodeVarintReserveSpec encodeVarint_len_bounds spqr_encode_varint_reserve_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageSerializeAtom SpqrMsgFmtPlacement
  SpqrMsgFmtCodeCtx bv_add_ofNat_eq uninit_split_at rawVecGrowCapGen_40_to_80)
open GeneratedLean.VDec.SpqrV5MsgSerDecomp (spqrMsgSer_cc spqrMsgSer_ccEntries spqrMsgSer_ccTable
  spqrMsgSer_hints spqrMsgSer_l1 spqrMsgSer_l2 spqrMsgSer_atom_ok)
open ProofLib.V4 (Val SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith
  FrameChunksAbLayout AtomLiveVeneersLoaded arm64V4Arch callConvToCallSig?
  readCallConvArgs isLiveAtomOffset atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall_enter midAllocaRes midAllocaRes_singleton)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  arm64ProgLinked_add abiCallOk_of_wpProgCall fnSpecAt_of_abiCallOk_gpr aapcs64GprVals
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1)

/-! ## 1. Contract 1 (EXPORT): `Message::serialize` (`spqrMessageSerializeSym`) -/

public section

@[expose] def msgSerializePhysNeed : Nat := mallocPhysCost 40 + reallocPhysCost 80
@[expose] def msgSerializeSlotsNeed : Nat := mallocSlotsCost 40 + reallocSlotsCost 80

@[expose] def spqrMessageSerializeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max allocStackNeed (112 + reallocStackNeed)
  pre := fun rb => ⌜rb.x0 = msgPtr ∧ rb.x1.truncate 32 = index ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgSerializePhysNeed ≤ physAvail ∧ msgSerializeSlotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ heap physAvail slotsAvail
  post := fun _ _ => ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - msgSerializePhysNeed ≤ physAfter ∧ slotsAvail - msgSerializeSlotsNeed ≤ slotsAfter⌝ ∗
    SpqrByteVecOwn block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗ heap physAfter slotsAfter

#derive_abi_frames spqrMessageSerializeSpec

end

private def mserSym : SymId := 5

private def mserProg : MidProg :=
  MidProg.add MidProg.empty mserSym
    { fn := spqrMsgSer_l2, cc := 0,
      abPred := FrameChunksAbLayout spqrMsgSer_hints.frameSize spqrMsgSer_hints.chunks }

private def mserSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.atomAddr spqrEncodeVarintAtom.id
  | 3 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_"
  | 4 => pl.atomAddr spqrDoReserveAtom.id
  | _ => pl.atomAddr spqrMessageSerializeAtom.id

private def mserStackOf (asn rsn : Nat) : SymId → Nat
  | 0 => 0
  | 1 => asn
  | 2 => 112 + rsn
  | 3 => 0
  | 4 => 112 + rsn
  | _ => 80 + Nat.max asn (112 + rsn)

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def alloc40V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa0 sa0 : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => ⌜xs = [40#64, 1#64] ∧ mallocPhysCost 40 ≤ pa0 ∧ mallocSlotsCost 40 ≤ sa0⌝ ∗ heap pa0 sa0)
    (fun xs rs =>
      let sz := (xs.headD 0#64).toNat
      let buf := rs.headD 0#64
      ⌜buf ≠ 0#64 ∧ buf.toNat + sz ≤ 2 ^ 64⌝ ∗ ptsToUninit buf sz ∗ block buf sz ∗
        heap (pa0 - mallocPhysCost sz) (sa0 - mallocSlotsCost sz))

private def encodeVarintV4Spec (val vecPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => ⌜xs = [val, vecPtr] ∧ bs.length + 10 ≤ 40⌝ ∗
      SpqrMsgVecCapOwn vecPtr bufPtr 40 bs)
    (fun _ _ => SpqrMsgVecCapOwn vecPtr bufPtr 40 (encodeVarint val bs))

private def doReserve80V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 5 0
    (fun xs =>
      ⌜xs = [selfPtr, BitVec.ofNat 64 bs.length, 32#64, 1#64, 1#64] ∧
        selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 40 ∧ bs.length + 32 ≤ 80 ∧
        reallocPhysCost 80 ≤ pa ∧ reallocSlotsCost 80 ≤ sa⌝ ∗
      ptsToU64 selfPtr .full 40#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (40 - bs.length) ∗
      block oldPtr 40 ∗ heap pa sa)
    (fun xs _ =>
      let newCap := match xs with
        | _ :: lenW :: addW :: _ => rawVecGrowCapGen 1 40 (lenW.toNat + addW.toNat)
        | _ => 0
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗
        heap (pa - reallocPhysCost newCap + freePhysRefund 40) (sa - reallocSlotsCost newCap))

private def mserV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ∃ₛ x1 : BitVec 64,
    ⌜args = [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 x1] ∧
      x1.truncate 32 = index ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgSerializePhysNeed ≤ pa0 ∧ msgSerializeSlotsNeed ≤ sa0⌝ ∗
    ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ heap pa0 sa0
  post := fun _ _ => ∃ₛ physAfter slotsAfter : Nat,
    ⌜pa0 - msgSerializePhysNeed ≤ physAfter ∧ sa0 - msgSerializeSlotsNeed ≤ slotsAfter⌝ ∗
    SpqrByteVecOwn block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗
    heap physAfter slotsAfter

private def mserExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pa0 sa0 : Nat) : Arm64EnvCtx where
  symAddr := mserSymAddr pl
  callConvs := spqrMsgSer_ccTable
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = shimV4Spec) ∨
    (sym = 1 ∧ cc = 2 ∧ spec = alloc40V4Spec m.Heap m.Block pa0 sa0) ∨
    (sym = 2 ∧ cc = 2 ∧ ∃ val vecPtr bufPtr bs, spec = encodeVarintV4Spec val vecPtr bufPtr bs) ∨
    (sym = 4 ∧ cc = 4 ∧ ∃ selfPtr oldPtr bs pa sa,
      spec = doReserve80V4Spec m.Heap m.Block selfPtr oldPtr bs pa sa)
  callsInd := fun _ _ _ => False

private theorem mser_no_tls : fnUsesTlsBase spqrMsgSer_l1 = false := by decide +kernel

private theorem mser_live_relocs_mem :
    ∀ r ∈ spqrMessageSerializeAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset spqrMsgSer_hints r.offset →
      r.offset ∈ [0x20, 0x30, 0x50, 0x5c, 0xf4, 0x108, 0x124, 0x1a0] := by
  unfold isLiveAtomOffset; decide +kernel

private theorem mser_live_veneers {pl : LinkPlacement} (hpl : SpqrMsgFmtPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded spqrMessageSerializeAtom spqrMsgSer_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hk hl => ?_
  have hoff := mser_live_relocs_mem r hr hk hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with h | h | h | h | h | h | h | h <;> rw [h]
  exacts [hpl.ven_mser_20, hpl.ven_mser_30, hpl.ven_mser_50, hpl.ven_mser_5c,
    hpl.ven_mser_f4, hpl.ven_mser_108, hpl.ven_mser_124, hpl.ven_mser_1a0]

private theorem mserExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl)
    (hcode_ev : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    Arm64ExtSound onExit ctx (mserExt pl m pa0 sa0) (mserStackOf allocStackNeed reallocStackNeed) .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, val, vecPtr, bufPtr, bs, rfl⟩ |
    ⟨rfl, rfl, selfPtr, oldPtr, bs, pa, sa, rfl⟩ <;> (
    dsimp only [mserExt, spqrMsgSer_ccTable, spqrMsgSer_ccEntries] at hCc
    injection hCc with hCc; subst hCc
    dsimp only [callConvToCallSig?] at hSig; injection hSig with hSig; subst hSig)
  · exact fnSpecAt_of_abiCallOk_gpr (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  · refine fnSpecAt_of_abiCallOk_gpr (le_refl _) ?_ ?_ (halloc pa0 sa0)
    · intro rb; dsimp only [rdlAllocSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hargs, hpa, hsa⟩ => ?_
      simp only [List.cons.injEq, and_true] at hargs; rw [hargs.1, hargs.2]
      exact pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, hpa, hsa⟩ Entails.rfl
    · intro rb rb'; dsimp only [rdlAllocSpec, aapcs64GprVals, List.headD]
      exact pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => pure_sepConj_intro_left ⟨hne, hbd⟩ Entails.rfl
  · refine fnSpecAt_of_abiCallOk_gpr
      (by dsimp [spqrEncodeVarintReserveSpec]; change _ ≤ 112 + reallocStackNeed; omega) ?_ (fun _ _ => Entails.rfl)
      (spqr_encode_varint_reserve_atom_ok val vecPtr bufPtr 40 bs hcode_ev)
    intro rb; dsimp only [spqrEncodeVarintReserveSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun ⟨hargs, hlen⟩ => ?_
    simp only [List.cons.injEq, and_true] at hargs
    have hb := (encodeVarint_len_bounds val bs).2
    exact pure_sepConj_intro_left ⟨hargs.1, hargs.2, by omega⟩ Entails.rfl
  · refine fnSpecAt_of_abiCallOk_gpr (le_refl _) ?_ ?_
      (spqr_do_reserve_grow_atom_ok m selfPtr oldPtr 1 1 40 bs pa sa reallocStackNeed hcode_dr hcode_fg
        hpl.ven_do_res_54 hpl.ven_fg_58 (fun oldReq => hrealloc oldPtr bs oldReq pa sa))
    · intro rb; dsimp only [doReserveGrowSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hargs, hself, holdNe, hbsLe, hbsFit, hpa, hsa⟩ => ?_
      simp only [List.cons.injEq, and_true] at hargs
      rcases hargs with ⟨h0, h1, h2, h3, h4⟩; rw [h0, h1, h2, h3, h4]
      have hgrow80 : rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs.length).toNat + (32#64 : BitVec 64).toNat) = 80 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact rawVecGrowCapGen_40_to_80 (bs.length + 32) (by omega)
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      exact ⟨rfl, hself, by decide, by decide, by decide, by decide, by decide, by decide,
        holdNe, hbsLe, by rw [Nat.one_mul, hgrow80]; decide,
        by rw [Nat.one_mul, hgrow80]; exact hpa, by rw [Nat.one_mul, hgrow80]; exact hsa⟩
    · intro rb rb'; dsimp only [doReserveGrowSpec, aapcs64GprVals]
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      simp only [Nat.one_mul] at hbd ⊢
      exact pure_sepConj_intro_left ⟨hne, hbd⟩ (by sep_perm)

private theorem mserLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl)
    (hcode_ev : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    Arm64ProgLinked onExit ctx mserProg (mserExt pl m pa0 sa0)
      (mserStackOf allocStackNeed reallocStackNeed) .sysv := by
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (mserExtSound m pa0 sa0 allocStackNeed reallocStackNeed hpl
      hcode_ev hcode_dr hcode_fg hshim halloc hrealloc)) rfl ?_
  intro envCtx _ _ _ hEnvCalls
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := spqrMsgSer_l2) (fnLo := spqrMsgSer_l1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers spqrMsgSer_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit spqrMessageSerializeAtom pl ctx
    spqrMsgSer_ccTable spqrMsgSer_cc spqrMsgSer_hints spqrMsgSer_l1 envCtx
    (Nat.max allocStackNeed (112 + reallocStackNeed))
    (fun d => mserStackOf allocStackNeed reallocStackNeed d.sym)
    rfl (fun _ h => h) mser_no_tls hcode
    (Entails.trans (affine_elim ctx) (mser_live_veneers hpl)) spqrMsgSer_atom_ok ?_ ?_
  · intro d hd
    simp only [spqrMsgSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.zero_le _, Nat.le_max_left _ _, Nat.le_max_right _ _, Nat.zero_le _, Nat.le_max_right _ _]
  · intro desc calleeCc sig spec hd hCc hSig hCall
    simp only [spqrMsgSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩
    · simpa [mserExt, mserSymAddr] using hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
    · simpa [mserExt, mserSymAddr] using hEnvCalls 1 2 calleeCc sig spec hCc hSig hCall
    · rw [show pl.resolveTarget (.atom _ 0) 0 = pl.atomAddr spqrEncodeVarintAtom.id by
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        change pl.atomAddr spqrEncodeVarintAtom.id + 0#64 + 0#64 = _; rw [BitVec.add_zero, BitVec.add_zero]]
      exact hEnvCalls 2 2 calleeCc sig spec hCc hSig hCall
    · simpa [mserExt, mserSymAddr] using hEnvCalls 3 3 calleeCc sig spec hCc hSig hCall
    · rw [show pl.resolveTarget (.atom _ 0) 0 = pl.atomAddr spqrDoReserveAtom.id by
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        change pl.atomAddr spqrDoReserveAtom.id + 0#64 + 0#64 = _; rw [BitVec.add_zero, BitVec.add_zero]]
      exact hEnvCalls 4 4 calleeCc sig spec hCc hSig hCall

private theorem cap_own_pack {vecPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hv24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length ≤ 40)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 40#64 ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (40 - bs.length)) ⊢
    SpqrMsgVecCapOwn vecPtr bufPtr 40 bs := by
  unfold SpqrMsgVecCapOwn; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hv24, hlen, by decide, hbufNe, hbufBd⟩ (by sep_perm)

private theorem alloca_reclaim_32 (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 : BitVec 64)
    (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w0 ∗
      ptsToU64 (ab 0 + 16#64) .full w1 ∗ ptsToU64 (ab 0 + 24#64) .full w2) ⊢
      |==> midAllocaRes arm64V4Arch.logic spqrMsgSer_l2.allocas ab := by
  have heq : (ptsToU64 (ab 0 + 8#64) .full w0 ∗ ptsToU64 (ab 0 + 16#64) .full w1 ∗
      ptsToU64 (ab 0 + 24#64) .full w2) =
      ptsTo (ab 0 + 8#64) .full ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) := by
    dsimp [ptsToU64]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl,
      ptsTo_append (by simp [leBytes64]), show (leBytes64 w0).length = 8 from rfl]
    simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl, AtomSep.sepConj_assoc]
  have h24 : (ptsToU64 (ab 0 + 8#64) .full w0 ∗ ptsToU64 (ab 0 + 16#64) .full w1 ∗
      ptsToU64 (ab 0 + 24#64) .full w2) ⊢ |==> ptsToUninit (ab 0 + 8#64) 24 := by
    rw [heq]; exact ptsTo_uninit_of_full (ab 0 + 8#64) _
  have hjoin : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) = ptsToUninit (ab 0) 32 :=
    (ptsToUninit_add (m := 8) (n := 24) (by decide)).symm
  have halloc_eq : spqrMsgSer_l2.allocas = [{ size := 32, align := 16 }] := rfl
  rw [halloc_eq, midAllocaRes_singleton]
  change _ ⊢ |==> (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp)
  refine Entails.trans (sepConj_mono_right _ h24) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
  refine bupd_mono (by rw [hjoin]; exact pure_sepConj_intro_left hab32 (by sep_perm))

private theorem encode_decode_w128 (d : List (BitVec 8)) (hd : d.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 d) = d := by
  change leBytes128 (Arm64.word128OfBytesLE d 0) = d
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ d.length)]
  simp [List.take_of_length_le (Nat.le_of_eq hd)]

private abbrev mserCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : Message spqrPolyApi) (index : BitVec 32) (pa0 sa0 : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mserProg, ext := mserExt pl m pa0 sa0, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := spqrMsgSer_l2, ab := ab,
    post := fun _ => |==> (midAllocaRes arm64V4Arch.logic spqrMsgSer_l2.allocas ab ∗
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa0 - msgSerializePhysNeed ≤ physAfter ∧ sa0 - msgSerializeSlotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter) }

private abbrev mserVecFrame (ab : ProofLib.V4.AllocaId → BitVec 64) (sretPtr ptr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (spLenW : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (ab 0 + 16#64) .full ptr ∗ ptsToU64 (ab 0 + 24#64) .full spLenW ∗
  ptsToUninit sretPtr 24 ∗ ptsTo ptr .full bs ∗
  ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private abbrev msgChunkFields (msgPtr : BitVec 64) (dqMsg : Dfrac) (epoch : BitVec 64)
    (tag : BitVec 8) (p0 p1 : List (BitVec 8)) (c : Chunk) : SepProp :=
  ptsToU64 msgPtr dqMsg epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
  ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index ∗
  ptsTo (msgPtr + 0x2c#64) dqMsg p1

section Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
  {msgPtr sretPtr : BitVec 64} {dqMsg : Dfrac} {msg : Message spqrPolyApi} {index : BitVec 32}
  {pa0 sa0 : Nat} {ab : ProofLib.V4.AllocaId → BitVec 64}

private theorem mser_blk25_ok (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64) (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (capF paF saF : Nat) (ptrF spLenW : BitVec 64) (outBs : List (BitVec 8))
    (hcp : 0 < capF) (hc63 : capF < 2 ^ 63) (hle : outBs.length ≤ capF)
    (hne : ptrF ≠ 0#64) (hbd : ptrF.toNat + capF ≤ 2 ^ 64)
    (hpa : pa0 - msgSerializePhysNeed ≤ paF) (hsa : sa0 - msgSerializeSlotsNeed ≤ saF)
    (hout : outBs = msg.serialize index) :
    (mserVecFrame ab sretPtr ptrF m.Block capF spLenW outBs ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF) ⊢
    (mserCtx pl m msgPtr sretPtr dqMsg msg index pa0 sa0 ab).wpBlk 25
      [.int .w64 (BitVec.ofNat 64 outBs.length), .int .w64 sretPtr] := by
  dsimp only [mserVecFrame]
  have hpair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (ab 0 + 16#64) .full ptrF) =
      ptsTo (ab 0 + 8#64) .full (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) := by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 8#64),
      BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
    ptsToUninit_add (m := 16) (n := 8) (by decide)
  refine Entails.trans (by sep_rw [hpair, hsret_sp]; sep_perm) ?_
  prog_enter; prog_steps_block
  have hsr : ptsTo sretPtr .full (Val.encodeLE .w128 (.v128 (ptrF ++ BitVec.ofNat 64 capF))) =
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF) := by
    change ptsTo sretPtr .full (leBytes128 (ptrF ++ BitVec.ofNat 64 capF)) = _
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq sretPtr]
  have hvec : (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full ptrF ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo ptrF .full outBs ∗
      ptsToUninit (ptrF + BitVec.ofNat 64 outBs.length) (capF - outBs.length) ∗
      m.Block ptrF capF) ⊢ SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) := by
    subst hout; unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ capF); refine Entails.trans ?_ (sepExists_intro _ ptrF)
    simp only [show capF ≠ 0 by omega, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hsret24, hle, hc63, hne, hbd⟩ (by sep_perm)
  have hex : (SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗
      MessageOwn msgPtr dqMsg msg ∗ m.Heap paF saF) ⊢
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa0 - msgSerializePhysNeed ≤ physAfter ∧ sa0 - msgSerializeSlotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn m.Block sretPtr .full (msg.serialize index) ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter := by
    refine Entails.trans ?_ (sepExists_intro _ paF); refine Entails.trans ?_ (sepExists_intro _ saF)
    exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl
  have hlen64 : ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 outBs.length))) =
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) := rfl
  refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
  refine Entails.trans ?_ (sepConj_mono_left _ (alloca_reclaim_32 ab (BitVec.ofNat 64 capF) ptrF spLenW hab32))
  sep_rw [hsr, hlen64, hpair.symm, hvec, hex]; sep_perm

private theorem mser_blk24_ok (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64) (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (bufPtr : BitVec 64) (pa1 sa1 : Nat) (bs2 : List (BitVec 8)) (tag : BitVec 8)
    (hbs2 : bs2.length ≤ 21) (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64)
    (hpa : pa0 - msgSerializePhysNeed ≤ pa1) (hsa : sa0 - msgSerializeSlotsNeed ≤ sa1)
    (hser : bs2 ++ [tag] = msg.serialize index) :
    (mserVecFrame ab sretPtr bufPtr m.Block 40 (BitVec.ofNat 64 bs2.length) bs2 ∗
      MessageOwn msgPtr dqMsg msg ∗ m.Heap pa1 sa1) ⊢
    (mserCtx pl m msgPtr sretPtr dqMsg msg index pa0 sa0 ab).wpBlk 24
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs2.length), .int .w64 (tag.zeroExtend 64)] := by
  dsimp only [mserVecFrame]
  rw [uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
  prog_enter; repeat (first | prog_pure | prog_store); prog_steps 1
  have hadd1 : BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) :=
    bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)
  have hlen : (bs2 ++ [tag]).length = bs2.length + 1 := by simp
  have hbyte : ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full (Val.encodeLE .w8 (.int .w8 tag)) =
      ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full [tag] := rfl
  rw [hadd1, hbyte, ← hlen]
  refine Entails.trans ?_
    (mser_blk25_ok hsret24 hab32 40 pa1 sa1 bufPtr (BitVec.ofNat 64 bs2.length) (bs2 ++ [tag])
      (by decide) (by decide) (by omega) hbufNe hbufBd hpa hsa hser)
  dsimp only [mserVecFrame]
  sep_rw [(ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)).symm]; sep_perm

private theorem mser_blk22_ok (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64) (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (bs3 p0 p1 : List (BitVec 8)) (tag : BitVec 8) (c : Chunk)
    (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hbs3 : bs3.length ≤ 32)
    (hrepack : (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
      ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
    (hser : bs3 ++ c.data.toList = msg.serialize index)
    (capF paF saF : Nat) (ptrF : BitVec 64)
    (hfitF : bs3.length + 32 ≤ capF) (hcapF63 : capF < 2 ^ 63)
    (hptrNe : ptrF ≠ 0#64) (hptrBd : ptrF.toNat + capF ≤ 2 ^ 64)
    (hpaF : pa0 - msgSerializePhysNeed ≤ paF) (hsaF : sa0 - msgSerializeSlotsNeed ≤ saF) :
    (mserVecFrame ab sretPtr ptrF m.Block capF (BitVec.ofNat 64 bs3.length) bs3 ∗
      msgChunkFields msgPtr dqMsg msg.epoch tag p0 p1 c ∗ m.Heap paF saF) ⊢
    (mserCtx pl m msgPtr sretPtr dqMsg msg index pa0 sa0 ab).wpBlk 22
      [.int .w64 (BitVec.ofNat 64 bs3.length), .int .w64 sretPtr, .int .w64 msgPtr] := by
  dsimp only [mserVecFrame, msgChunkFields]
  have ha2a : (msgPtr + 0x0a#64) + 0x20#64 = msgPtr + 0x2a#64 := by bv_solve
  have hd32 : c.data.toList.length = 32 := c.data.2
  let d0 := c.data.toList.take 16; let d1 := c.data.toList.drop 16
  have hd0 : d0.length = 16 := by simp [d0, hd32]
  have hd1 : d1.length = 16 := by simp [d1, hd32]
  have hsplit_c : ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList =
      (ptsTo (msgPtr + 0x0a#64) dqMsg d0 ∗ ptsTo (msgPtr + 0x1a#64) dqMsg d1) := by
    conv => lhs; rw [← List.take_append_drop 16 c.data.toList]
    rw [ptsTo_append (by rw [hd0, hd1]; decide), hd0, BitVec.add_assoc]; rfl
  have hsp32 : ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) 32 =
      (ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length) 16 ∗ ptsToUninit (ptrF + BitVec.ofNat 64 bs3.length + 16#64) 16) :=
    ptsToUninit_add (m := 16) (n := 16) (by decide)
  rw [hsplit_c, uninit_split_at ptrF bs3.length 32 capF hfitF hcapF63, hsp32]
  prog_enter; repeat (first | prog_pure | prog_load | prog_store); prog_steps 1
  have hd01 : (ptsTo (ptrF + BitVec.ofNat 64 bs3.length) .full d0 ∗
      ptsTo (ptrF + BitVec.ofNat 64 bs3.length + 16#64) .full d1) =
      ptsTo (ptrF + BitVec.ofNat 64 bs3.length) .full c.data.toList := by
    have h := (ptsTo_append (addr := ptrF + BitVec.ofNat 64 bs3.length) (dq := .full) (bs1 := d0) (bs2 := d1) (by omega)).symm
    rw [hd0, show d0 ++ d1 = c.data.toList from List.take_append_drop 16 c.data.toList] at h; exact h
  have hc_own : (ptsTo (msgPtr + 0x0a#64) dqMsg c.data.toList ∗ ptsToU16 (msgPtr + 0x2a#64) dqMsg c.index) ⊢
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c := by
    unfold ChunkOwn; rw [ha2a]; exact pure_sepConj_intro_left (by bv_solve) Entails.rfl
  have hpack_msg : msgChunkFields msgPtr dqMsg msg.epoch tag p0 p1 c ⊢ MessageOwn msgPtr dqMsg msg := by
    dsimp only [msgChunkFields]
    refine Entails.trans ?_ (Entails.trans (pure_sepConj_intro_left hmsg48 Entails.rfl) hrepack)
    sep_rw [hc_own]; sep_perm
  have hadd32 : BitVec.ofNat 64 bs3.length + 32#64 = BitVec.ofNat 64 (bs3.length + 32) :=
    bv_add_ofNat_eq (by omega : bs3.length + 32 < 2 ^ 64)
  have hout_len : (bs3 ++ c.data.toList).length = bs3.length + 32 := by rw [List.length_append, hd32]
  rw [encode_decode_w128 d0 hd0, encode_decode_w128 d1 hd1, hadd32, ← hout_len]
  refine Entails.trans ?_
    (mser_blk25_ok hsret24 hab32 capF paF saF ptrF (BitVec.ofNat 64 bs3.length) (bs3 ++ c.data.toList)
      (by omega) hcapF63 (by rw [hout_len]; exact hfitF) hptrNe hptrBd hpaF hsaF hser)
  dsimp only [mserVecFrame]
  dsimp only [msgChunkFields] at hpack_msg
  sep_rw [hd01,
    (ptsTo_append (addr := ptrF) (bs1 := bs3) (bs2 := c.data.toList) (Nat.le_trans (by rw [hd32]; omega : _ ≤ 64) (by decide))).symm,
    hsplit_c.symm, hpack_msg]
  sep_perm

private theorem mser_blk21_ok (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64) (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (bufPtr : BitVec 64) (pa1 sa1 : Nat) (bs2 p0 p1 : List (BitVec 8)) (tag : BitVec 8) (c : Chunk)
    (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hbs2 : bs2.length ≤ 21)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + 40 ≤ 2 ^ 64)
    (hpa_r : reallocPhysCost 80 ≤ pa1) (hpa_b : pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80)
    (hsa_r : reallocSlotsCost 80 ≤ sa1) (hsa_b : sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80)
    (hrepack : (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
      ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
    (hser : encode_chunk (P := spqrPolyApi) c (bs2 ++ [tag]) = msg.serialize index) :
    (mserVecFrame ab sretPtr bufPtr m.Block 40 (BitVec.ofNat 64 bs2.length) bs2 ∗
      ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗ m.Heap pa1 sa1) ⊢
    (mserCtx pl m msgPtr sretPtr dqMsg msg index pa0 sa0 ab).wpBlk 21
      [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 (BitVec.ofNat 64 bs2.length), .int .w64 (tag.zeroExtend 64)] := by
  dsimp only [mserVecFrame]
  have ha24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
  have ha2a : (msgPtr + 0x0a#64) + 0x20#64 = msgPtr + 0x2a#64 := by bv_solve
  have h16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_solve
  have h24 : (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 := by bv_solve
  unfold ChunkOwn
  rw [ha2a, uninit_split_at bufPtr bs2.length 1 40 (by omega) (by decide)]
  refine Entails.trans (Q := ⌜(msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm)
    (pure_sepConj_elim_left fun _ => ?_)
  prog_enter; prog_steps_block
  have hadd1 : BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) :=
    bv_add_ofNat_eq (by omega : bs2.length + 1 < 2 ^ 64)
  have hlen1 : (bs2 ++ [tag]).length = bs2.length + 1 := by simp
  have hbyte : ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full (Val.encodeLE .w8 (.int .w8 tag)) =
      ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full [tag] := rfl
  have hlen64 : ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs2.length + 1#64))) =
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2 ++ [tag]).length) := by rw [hadd1, ← hlen1]; rfl
  rw [hbyte, hlen64, ← hlen1]
  obtain ⟨bs3, hbs3_eq⟩ : ∃ bs3, bs3 = encodeVarint (c.index.zeroExtend 64) (bs2 ++ [tag]) := ⟨_, rfl⟩
  have hbs3_le32 : bs3.length ≤ 32 := by
    have hb := encodeVarint_len_bounds (c.index.zeroExtend 64) (bs2 ++ [tag])
    rw [← hbs3_eq] at hb; simp only [List.length_append, List.length_cons, List.length_nil] at hb; omega
  have hpack1 : (ptsToU64 (ab 0 + 8#64) .full 40#64 ∗ ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (bs2 ++ [tag]).length) ∗
      ptsTo bufPtr .full bs2 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full [tag] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2 ++ [tag]).length) (40 - (bs2 ++ [tag]).length)) ⊢
      SpqrMsgVecCapOwn (ab 0 + 8#64) bufPtr 40 (bs2 ++ [tag]) := by
    refine Entails.trans ?_ (cap_own_pack ha24 (bs := bs2 ++ [tag]) (by omega) hbufNe hbufBd)
    rw [h16, h24, ptsTo_append (addr := bufPtr) (bs1 := bs2) (bs2 := [tag]) (by simp; omega)]; sep_perm
  refine Entails.trans (by sep_rw [hpack1]; sep_perm) ?_
  refine wpProgOps_call_ext_gpr1 (P := mserProg) (ext := mserExt pl m pa0 sa0) rfl
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, c.index.zeroExtend 64, ab 0 + 8#64, bufPtr, bs2 ++ [tag], rfl⟩)))
    rfl rfl (by rw [AtomSep.sepConj_assoc]; exact pure_sepConj_intro_left ⟨rfl, by simp; omega⟩ Entails.rfl) ?_
  intro _; rw [← hbs3_eq]
  dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [h16, h24, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  have hser' : bs3 ++ c.data.toList = msg.serialize index := by rw [hbs3_eq]; exact hser
  prog_steps_block
  split
  · prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (P := mserProg) (ext := mserExt pl m pa0 sa0)
      (F := ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 bs3.length) ∗ ptsToUninit (ab 0) 8 ∗
        ptsToUninit sretPtr 24 ∗ ⌜(msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64⌝ ∗
        msgChunkFields msgPtr dqMsg msg.epoch tag p0 p1 c)
      rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 8#64, bufPtr, bs3, pa1, sa1, rfl⟩)))
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 bs3.length, 32#64, 1#64, 1#64]) rfl rfl ?_ ?_
    · conv_rhs => rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_intro_left ⟨rfl, by bv_solve, hbufNe, by omega, by omega, hpa_r, hsa_r⟩ ?_
      dsimp only [msgChunkFields]; rw [h16]; sep_perm
    · have hgrow80 : rawVecGrowCapGen 1 40 ((BitVec.ofNat 64 bs3.length).toNat + (32#64 : BitVec 64).toNat) = 80 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact rawVecGrowCapGen_40_to_80 (bs3.length + 32) (by omega)
      dsimp only; rw [hgrow80, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hne_new, hbd_new⟩ => ?_
      rw [h16]; repeat prog_pure; prog_steps 1
      refine Entails.trans ?_
        (mser_blk22_ok hsret24 hab32 bs3 p0 p1 tag c hmsg48 hbs3_le32 hrepack hser'
          80 (pa1 - reallocPhysCost 80 + freePhysRefund 40) (sa1 - reallocSlotsCost 80) newPtr
          (by omega) (by decide) hne_new hbd_new (by omega) hsa_b)
      dsimp only [mserVecFrame, msgChunkFields]; sep_perm
  · rename_i hls
    have hbs3_le8 : bs3.length ≤ 8 := by simp only [BitVec.ule, decide_eq_true_eq] at hls; bv_solve
    refine Entails.trans ?_
      (mser_blk22_ok hsret24 hab32 bs3 p0 p1 tag c hmsg48 hbs3_le32 hrepack hser'
        40 pa1 sa1 bufPtr (by omega) (by decide) hbufNe hbufBd (by omega) (by omega))
    dsimp only [mserVecFrame, msgChunkFields]; sep_perm

end Blocks

set_option hygiene false in
local macro "mser_dispatch_tail" : tactic => `(tactic| (
  prog_steps_block
  repeat (prog_enter; prog_steps_block)
  simp only [hbeq40, hbne40, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  prog_enter; repeat prog_pure; prog_steps 2))

set_option hygiene false in
local macro "mser_unit_arm" tagLit:term:max : tactic => `(tactic| (
  refine Entails.trans (Q := fArm ∗ ∃ₛ tail : List (BitVec 8), ⌜tail.length = 39⌝ ∗
    ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg tail)
    (by dsimp only [fArm, mserVecFrame, pa1, sa1]; sep_cancel) ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun tail => ?_
  refine Entails.trans (Q := ⌜tail.length = 39⌝ ∗
    (fArm ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg tail))
    (by sep_perm) (pure_sepConj_elim_left fun htail => ?_)
  dsimp only [fArm, mserVecFrame]; mser_dispatch_tail
  have hmsg_re : (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗
      ptsTo (msgPtr + 9#64) dqMsg tail) ⊢ MessageOwn msgPtr dqMsg msg := by
    unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hmsg48 (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left htail Entails.rfl
  refine Entails.trans ?_ (mser_blk24_ok hsret24 hab32 bufPtr pa1 sa1 bs2 $tagLit hbs2_le hbufNe hbufBd
    (by omega) (by omega) (by rw [hser_pre]; simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8]))
  dsimp only [mserVecFrame]; sep_rw [hmsg_re]; sep_perm))

set_option hygiene false in
local macro "mser_chunk_arm" tagLit:term:max : tactic => `(tactic| (
  change Chunk at c
  refine Entails.trans (Q := fArm ∗ ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
    ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
    ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)
    (by dsimp only [fArm, mserVecFrame, pa1, sa1]; sep_cancel) ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
  refine Entails.trans (Q := ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
    (fArm ∗ ptsToU8 (msgPtr + 8#64) dqMsg $tagLit ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
      ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    (by sep_perm) (pure_sepConj_elim_left fun hp01 => ?_)
  dsimp only [fArm, mserVecFrame]; mser_dispatch_tail
  refine Entails.trans ?_ (mser_blk21_ok hsret24 hab32 bufPtr pa1 sa1 bs2 p0 p1 $tagLit c
    hmsg48 hbs2_le hbufNe hbufBd hpa1_r hpa1_b hsa1_r hsa1_b
    (by unfold MessageOwn; rw [hpay]; dsimp only; refine pure_sepConj_elim_left fun hm =>
        pure_sepConj_intro_left hm (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ p0)
        refine Entails.trans ?_ (sepExists_intro _ p1)
        exact pure_sepConj_intro_left hp01 Entails.rfl)
    (by rw [hser_pre]; simp [Message.serialize, hpay, MessageType.from_payload, MessageType.toU8]))
  dsimp only [mserVecFrame]; sep_perm))

public section

theorem spqr_message_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageSerializeAtom pl) (hcode_ev : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageSerializeAtom.id) ctx
      (spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrMsgSer_cc
      (mserStackOf allocStackNeed reallocStackNeed mserSym)
      (mserV4Spec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0))
    (le_refl _) ?_ (fun _ _ => Entails.rfl) ?_
  · intro rb; dsimp only [spqrMessageSerializeSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, mserV4Spec, readCallConvArgs]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hsret24, hpa, hsa⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    exact pure_sepConj_intro_left ⟨by subst hx0 hsret; rfl, hx1, hsret24, hpa, hsa⟩ Entails.rfl
  · refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := mserSym) (ccId := 0) (cc := spqrMsgSer_cc)
      (spec := mserV4Spec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0)
      (mserLinked m pa0 sa0 allocStackNeed reallocStackNeed hpl hcode hcode_ev hcode_dr hcode_fg hshim halloc hrealloc)
      rfl rfl ?_
    intro args; dsimp only [mserV4Spec]
    refine sepExists_elim fun x1 => pure_sepConj_elim_left fun ⟨hargs, hx1_32, hsret24, hpa0, hsa0⟩ => ?_
    subst hargs
    refine wpProgCall_enter (A := arm64V4Arch) (mf := _) rfl rfl ?_
    intro ab _
    have halloc_eq : spqrMsgSer_l2.allocas = [{ size := 32, align := 16 }] := rfl
    change (ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa0 sa0) ∗
      midAllocaRes arm64V4Arch.logic spqrMsgSer_l2.allocas ab ⊢
      (mserCtx pl m msgPtr sretPtr dqMsg msg index pa0 sa0 ab).wpFn [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 x1]
    rw [halloc_eq, midAllocaRes_singleton]
    change (ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa0 sa0) ∗
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ⊢ _
    refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 32 ∗ ptsToUninit sretPtr 24 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa0 sa0)
      (by sep_perm) (pure_sepConj_elim_left fun hab32 => ?_)
    have ha24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
    prog_enter; prog_steps_block
    prog_ext_call! (Or.inl ⟨rfl, rfl, rfl⟩ : (mserExt pl m pa0 sa0).calls 0 1 shimV4Spec) => _
    prog_steps_block
    prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) :
      (mserExt pl m pa0 sa0).calls 1 2 (alloc40V4Spec m.Heap m.Block pa0 sa0)) => bufPtr
    · exact ⟨rfl, by dsimp [msgSerializePhysNeed] at hpa0; omega,
        by dsimp [msgSerializeSlotsNeed] at hsa0; omega⟩
    · rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hbufNe, hbufBd⟩ => ?_
      simp only [List.headD, show (40#64 : BitVec 64).toNat = 40 from rfl] at hbufNe hbufBd ⊢
      prog_steps_block; prog_branch
      conv_lhs => unfold MessageOwn
      refine Entails.trans (Q := ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hmsg48 => ?_)
      prog_alloca_split (ab 0) into [8, 8, 8, 8]
      have hb_sp : ptsToUninit bufPtr 40 = (ptsToUninit bufPtr 1 ∗ ptsToUninit (bufPtr + 1#64) 39) :=
        ptsToUninit_add (m := 1) (n := 39) (by decide)
      refine Entails.trans (by sep_rw [hb_sp]; sep_perm) ?_
      prog_enter; prog_steps_block
      have h16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_solve
      have h24 : (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 := by bv_solve
      have hpack0 : (ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 40#64)) ∗
          ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 bufPtr)) ∗
          ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗
          ptsTo bufPtr .full (Val.encodeLE .w8 (.int .w8 1#8)) ∗ ptsToUninit (bufPtr + 1#64) 39) ⊢
          SpqrMsgVecCapOwn (ab 0 + 8#64) bufPtr 40 [1#8] := by
        refine Entails.trans ?_ (cap_own_pack ha24 (bs := [1#8]) (by decide) hbufNe hbufBd)
        rw [h16, h24]; sep_perm
      refine Entails.trans (by sep_rw [hpack0]; sep_perm) ?_
      obtain ⟨bs1, hbs1_eq⟩ : ∃ bs1, bs1 = encodeVarint msg.epoch [1#8] := ⟨_, rfl⟩
      have hbs1_le : bs1.length ≤ 11 := by
        have := (encodeVarint_len_bounds msg.epoch [1#8]).2; rw [← hbs1_eq] at this; simp at this; exact this
      refine wpProgOps_call_ext_gpr1 (P := mserProg) (ext := mserExt pl m pa0 sa0) rfl
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, msg.epoch, ab 0 + 8#64, bufPtr, [1#8], rfl⟩)))
        rfl rfl (by rw [AtomSep.sepConj_assoc]; exact pure_sepConj_intro_left ⟨rfl, by decide⟩ Entails.rfl) ?_
      intro _; rw [← hbs1_eq]; prog_steps_block
      obtain ⟨bs2, hbs2_eq⟩ : ∃ bs2, bs2 = encodeVarint (index.zeroExtend 64) bs1 := ⟨_, rfl⟩
      have hbs2_le : bs2.length ≤ 21 := by
        have := (encodeVarint_len_bounds (index.zeroExtend 64) bs1).2; rw [← hbs2_eq] at this; omega
      refine wpProgOps_call_ext_gpr1 (P := mserProg) (ext := mserExt pl m pa0 sa0) rfl
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, index.zeroExtend 64, ab 0 + 8#64, bufPtr, bs1, rfl⟩)))
        (xs := [index.zeroExtend 64, ab 0 + 8#64])
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hx1_32]) rfl
        (by rw [AtomSep.sepConj_assoc]; exact pure_sepConj_intro_left ⟨rfl, by omega⟩ Entails.rfl) ?_
      intro _; rw [← hbs2_eq]
      dsimp only [SpqrMsgVecCapOwn]; simp only [show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [h16, h24, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun _ => ?_
      let pa1 := pa0 - mallocPhysCost 40; let sa1 := sa0 - mallocSlotsCost 40
      have hpa1_r : reallocPhysCost 80 ≤ pa1 := by dsimp [pa1, msgSerializePhysNeed] at hpa0 ⊢; omega
      have hpa1_b : pa0 - msgSerializePhysNeed ≤ pa1 - reallocPhysCost 80 := by dsimp [pa1, msgSerializePhysNeed] at hpa0 ⊢; omega
      have hsa1_r : reallocSlotsCost 80 ≤ sa1 := by dsimp [sa1, msgSerializeSlotsNeed] at hsa0 ⊢; omega
      have hsa1_b : sa0 - msgSerializeSlotsNeed ≤ sa1 - reallocSlotsCost 80 := by dsimp [sa1, msgSerializeSlotsNeed] at hsa0 ⊢; omega
      have hser_pre : bs2 = encodeVarint (index.zeroExtend 64) (encodeVarint msg.epoch [1#8]) := by rw [hbs2_eq, hbs1_eq]
      let fArm : SepProp :=
        mserVecFrame ab sretPtr bufPtr m.Block 40 (BitVec.ofNat 64 bs2.length) bs2 ∗
        m.Heap pa1 sa1 ∗ ptsToU64 msgPtr dqMsg msg.epoch
      have hbeq40 : (BitVec.ofNat 64 bs2.length == 40#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
      have hbne40 : (BitVec.ofNat 64 bs2.length != 40#64) = true := by simp [bne, hbeq40]
      rcases hpay : msg.payload with _ | ⟨c⟩ | ⟨c⟩ | ⟨c⟩ | ⟨b⟩ | ⟨c⟩ | ⟨c⟩ <;> dsimp only
      · mser_unit_arm 0#8
      · mser_chunk_arm 1#8
      · mser_chunk_arm 2#8
      · mser_chunk_arm 3#8
      · mser_unit_arm 4#8
      · mser_chunk_arm 5#8
      · mser_chunk_arm 6#8

/-- **EXPORT** verification of `spqrMessageSerializeSym` (`Message::serialize`). -/
theorem spqr_message_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa0 sa0 allocStackNeed reallocStackNeed : Nat) (hpl : SpqrMsgFmtPlacement pl) (hctx : ctx ⊢ SpqrMsgFmtCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ oldPtr curBs oldReq pa sa, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr curBs oldReq pa sa reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrMessageSerializeSym) ctx
      (spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_msg_ser]; unfold SpqrMsgFmtCodeCtx at hctx
  exact spqr_message_serialize_atom_ok m msgPtr sretPtr dqMsg msg index pa0 sa0 allocStackNeed reallocStackNeed hpl
    (Entails.trans hctx (by sep_cancel)) (Entails.trans hctx (by sep_cancel))
    (Entails.trans hctx (by sep_cancel)) (Entails.trans hctx (by sep_cancel)) hshim halloc hrealloc

end

end LibsignalBinary.Proofs.Spqr.MsgSerialize
