/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.ProtoRecPrevIterNextDecomp
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c

/-!
# `PreviousSessionStates::next` VDec V2 Contract (`P063`, `Protocol.SessionRecord4`)

Proves `previous_session_states_next_atom_ok` (`P063`) via `ProofLib.VDec.V2`
(`GeneratedLean.VDec.ProtoRecPrevIterNextDecomp`) over
`SessionMerge1a.decodeSessionStructureAt 100` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_ofAbiSpec abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx ro_alias_cst16_off4e0
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own decodeVarintSliceSpec)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData
  decodeSubmessageLoop mergeSessionStructureField decodeSessionStructureAt
  varintErrPhys varintErrSlots ssMergeFieldPhys ssMergeFieldSlots
  submessageLoopPhys submessageLoopSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  drop_chain decodeVarint_fast1 prostDecodeErrLe_of_err0
  prostDecodeErrLe_to_box4 prostDecodeErrLe_peek_nz prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ofNat64_eq_zero_iff prostDecodeErrLe_of_inner0
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  proto_cap_lt64 subDecodeVarintSliceSpec subDecodeVarintSlowSpec
  sub_decode_varint_slice_ok sub_decode_varint_slow_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 ptsTo_split_at_drop
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ptsTo_pair64_split decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionStatesNextAtom prevSessionDecodePhys prevSessionDecodeSlots
  ProtocolSessionRecordCodecs sessionStructureMergeFieldSpec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextPhys prevNextSlots PrevNextBounded
  prevNextSubStack prevNextStackNeed prevNextSubStack_bounds
  previousSessionStatesNextSpec
  cst16_off4e0_extract cst16_off4e0_le128 lanon_169_extract lanon_169_len lanon_169_bound
  pack_empty_session_structure
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.ProtoRecPrevIterNextDecomp (
  protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
  protoRecPrevIterNext_decompiled
)

/-! ## 1. ProofLib V2 Infrastructure & Memory Helpers -/

private abbrev g0 : List RegLoc := []
private abbrev g1 : List RegLoc := [.x 0]
private abbrev g2 : List RegLoc := [.x 0, .x 1]
private abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
private abbrev g5 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4]

private abbrev p063Cfg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CallCfg :=
  CallCfg.ofFn pl protoRecPrevIterNextMachCFG protoRecPrevIterNextHints (prevNextSubStack m) .sysv

private abbrev p063StaticCfg : CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs protoRecPrevIterNextMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := protoRecPrevIterNextMachCFG.sretSyms
    retCount := protoRecPrevIterNextHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf protoRecPrevIterNextMachCFG.symSimdSigs
    vretCount := protoRecPrevIterNextHints.retVRegs.length }

private abbrev p063Target (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match protoRecPrevIterNextMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

private theorem checkCall_p063 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : p063StaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ prevNextSubStack m) :
    VDec.V2.arm64V2Arch.checkCall (p063Cfg m) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, p063Cfg, p063StaticCfg, CallCfg.ofFn, CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

set_option hygiene false in
local macro "v2_call_c" sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ prevNextSubStack m := ?_
  swap
  $hst
  have hchk_tmp := checkCall_p063 m (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ AtomSep.ABI.V2.FnSpecAt onExit (p063Target pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [p063Target, protoRecPrevIterNextMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g5, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))


set_option hygiene false in
local macro "p063_memcpy" bs:ident hlen:term:max dst:term:max src:term:max hdst:tactic hsrc:tactic hd:ident hs:ident hdo:ident : tactic => `(tactic| (
  v2_call_c 2 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt_ctx .full $bs c.hpl c.hrt) stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit; · exact ⟨by change ($bs).length = _; exact $hlen, by $hdst:tactic, by $hsrc:tactic⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %mcRet [$hdo:ident [$hs:ident %_hmc]]))

set_option hygiene false in
local macro "p063_key_err" tag:num wexpr:term:max hpre_step:tactic hpost_step:tactic : tactic => `(tactic| (
  simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
    hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
  $hpre_step
  iMod (forget_cursor (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
    (rawBuf + BitVec.ofNat 64 (raw.length - bs1.length)) bs1) with [hcur] as [hab680 hab320]
  $hpost_step
  rw [show $wexpr = speTagBaseWord + BitVec.ofNat 64 $tag by decide]
  iApply (p063_err_kind_b24 c (speTagBaseWord + BitVec.ofNat 64 $tag) $tag sd paCur saCur
    (ptsTo rawBuf dqSlice raw ∗ R) (by decide) rfl
    (by unfold varintErrPhys at hpa_in; omega) (by unfold varintErrSlots at hsa_in; omega) fun rv => by
      rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
      iApply (hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        (by unfold varintErrPhys at hpa_out; omega) (by unfold varintErrSlots at hsa_out; omega)); iFrame)))

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem forget_sliceRef (p ptr : BitVec 64) (len : Nat) :
    SliceRefOwn p ptr len ⊢ |==> ptsToUninit p 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  iStart as [h0 h1]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length ptr)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 len))) with [h1] as u1
  iModIntro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; iFrame

private theorem forget_cursor (bp sl ptr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sl ptr bs ⊢ |==> (ptsToUninit bp 8 ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iStart as [%_h [hbp [h0 h1]]]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length sl)) with [hbp] as ubp
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length ptr)) with [h0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 bs.length))) with [h1] as u1
  iModIntro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; iFrame

private theorem ptsToU64_eq_u32_pair (p w : BitVec 64) :
    ptsToU64 p .full w = (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  have hb : leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
    repeat (apply congrArg₂ List.cons; · bv_solve)
    rfl
  dsimp only [ptsToU64, ptsToU32]
  have hl1 : (leBytes32 (w.truncate 32)).length = 4 := by simp [leBytes32]
  have hl2 : (leBytes32 ((w >>> 32).truncate 32)).length = 4 := by simp [leBytes32]
  rw [hb, ptsTo_append (by rw [hl1, hl2]; decide), hl1]

private theorem p063_split_out344 (p : BitVec 64) :
    ptsToUninit p 344 ⊢ ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 320 := by
  have h : ptsToUninit p 344 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 320) := by
    rw [ptsToUninit_add (addr := p) (m := 24) (n := 320) (by decide),
        ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide), sepConj_assoc]
  exact Entails.of_eq h

private theorem p063_u336_eq (a : BitVec 64) :
    ptsToUninit (a + 336#64) 344 = (ptsToUninit (a + 336#64) 320 ∗ ptsToUninit (a + 656#64) 24) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_add (addr := a + 336#64) (m := 320) (n := 24) (by decide)

private theorem p063_split_ab320_8_8_304 (a : BitVec 64) :
    ptsToUninit a 320 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 304) := by
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 304) (by decide),
      ptsToUninit_add (addr := a) (m := 8) (n := 8) (by decide), sepConj_assoc]

private theorem alloca_join_688 (a : BitVec 64) :
    (ptsToUninit a 320 ∗ ptsToUninit (a + 320#64) 16 ∗ ptsToUninit (a + 336#64) 344 ∗ ptsToUninit (a + 680#64) 8) =
      ptsToUninit a 688 := by
  have sp := fun (q : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := m) (n := n) h
  conv_rhs =>
    rw [show (688 : Nat) = 320 + (16 + (344 + 8)) from rfl, sp a 320 _ (by decide),
      sp _ 16 _ (by decide), sp _ 344 _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem p063_forget_ab24 (a w0 w8 : BitVec 64) (bs16 : List (BitVec 8)) (h16 : bs16.length = 8) :
    (ptsTo a .full (leBytes32 (BitVec.truncate 32 w0)) ∗
      ptsTo (a + 4#64) .full (leBytes32 (BitVec.truncate 32 (w0 >>> 32))) ∗
      ptsTo (a + 8#64) .full (leBytes64 w8) ∗
      ptsTo (a + 16#64) .full bs16) ⊢ |==> ptsToUninit a 24 := by
  iStart as [a0 [a4 [a8 a16]]]
  iDestruct (Entails.of_eq (ptsToU64_eq_u32_pair a w0).symm) with [a0 a4] as a0_8
  dsimp only [ptsToU64]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length w0)) with [a0_8] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length w8)) with [a8] as u8
  iMod (forget_ptsTo h16) with [a16] as u16
  iModIntro
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
  iFrame

private theorem extract_vec_slice_ptsTo {block : BitVec 64 → Nat → SepProp}
    (rawBuf : BitVec 64) (dq : Dfrac) (eCap : Nat) (raw : List (BitVec 8)) (hle : raw.length ≤ eCap) :
    (if eCap = 0 then emp
     else ptsTo rawBuf dq raw ∗
       (if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ block rawBuf eCap else emp)) =
    (ptsTo rawBuf dq raw ∗
      if eCap = 0 then emp
      else if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ block rawBuf eCap else emp) := by
  by_cases h0 : eCap = 0
  · subst h0; have hr : raw = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; simp only [↓reduceIte, ptsTo_nil, AtomSep.emp_sepConj]
  · simp only [h0, ↓reduceIte]

private theorem memcpy_in_rt_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq bs hpl.runtime.sym_memcpy)

private structure P063Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  allocaBase : AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp
  outPtr : BitVec 64
  hout344 : outPtr.toNat + 344 ≤ 2 ^ 64
  hab0 : (allocaBase 0).toNat + 688 ≤ 2 ^ 64
  h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId ≠ 0#64

section P063Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P063Ctx (ctx := ctx) m)

private abbrev P063Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p063Cfg m) protoRecPrevIterNextIR c.allocaBase c.post blk args c.tailPost

private abbrev P063Ctx.cur (rawBuf : BitVec 64) (raw cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
    (rawBuf + BitVec.ofNat 64 (raw.length - cur.length)) cur

/-! ## 2. Error Cleanup (`B25..B27`, `B24`) & EOF Return (`B19..B20, B27`) -/

private theorem p063_err_drop_b25 (errPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat) (R : SepProp)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some none) ∗ m.Heap pa sa ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
        c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗
      ProstDecodeErrLeOwn m.Block 3 errPtr ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 25 [.i64 errPtr, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [herr [hheap hR]]]]]]]]
  wp_steps
  v2_call_c 4 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.allocaBase 0 + 336#64) sd pa sa m.freeStackNeed)
    (drop_glue_session_structure_atom_ok m (c.allocaBase 0 + 336#64) sd pa sa c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueSessionStructureSpec]; exact hbds.2.2.2.1)
  dsimp only [dropGlueSessionStructureSpec]
  iSplitL [hsd hheap]
  · iSplit; · rfl
    iFrame
  iIntros [hab336 hheap]
  wp_steps; wp_jump; wp_steps
  iDestruct (prostDecodeErrLe_to_box4 m.Block 3 errPtr) with [herr] as herr4
  v2_call_c 3 g1 g0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr 4 pa sa m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok m errPtr 4 pa sa c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueDecodeErrorBoxSpec]; exact hbds.2.2.2.2)
  dsimp only [dropGlueDecodeErrorBoxSpec]
  iSplitL [herr4 hheap]
  · iSplit; · rfl
    iFrame
  iIntros hheap
  wp_steps
  rw [show (p063Cfg m).symAddr 8 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId from BitVec.add_zero _]
  wp_jump
  iDestruct (p063_split_out344 c.outPtr) with [hout] as [hout16 [hout16_8 hout24]]
  iDestruct (Entails.of_eq (p063_u336_eq (c.allocaBase 0))) with [hab336] as [hab336_320 hab656_24]
  iMaterialize hab336_320 as ⟨%tail320, %ht320, hsrc320⟩
  wp_steps
  p063_memcpy tail320 ht320 (c.outPtr + 24#64) (c.allocaBase 0 + 336#64) (have := c.hout344; bv_omega) (have := c.hab0; bv_omega) hout24 hsrc320 hout24
  iMod (forget_ptsTo ht320) with [hsrc320] as hab336_320
  iDestruct (c.hro169) with [#hctx] as #hro169
  iDestruct (lanon_169_extract pl) with [#hro169] as #hstr169
  iDestruct (lanon_169_bound pl) with [#hro169] as %h169_bnd
  wp_ret
  iApply (hret mcRet)
  rw [← alloca_join_688 (c.allocaBase 0), p063_u336_eq]
  dsimp only [PrevIterNextOutOwn, ptsToU64]
  iSplitR [hab0 hab320 hab336_320 hab656_24 hab680 hheap hR]; swap; · iFrame
  iExists (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId),
    lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes, tail320
  iSplit; · exact ⟨c.h169_nz, by rw [lanon_169_len]; decide, by rw [lanon_169_len]; exact h169_bnd, ht320⟩
  rw [lanon_169_len]
  iFrame

private theorem p063_err_kind_b24 (w : BitVec 64) (tag : Nat) (sd : ProtoSessionData)
    (pa sa : Nat) (R : SepProp)
    (htag_lt : tag < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 tag)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some none) ∗
        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
        c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 24 [.i64 w, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [hheap hR]]]]]]]
  iDestruct (show ptsToUninit (c.allocaBase 0) 320 ⊢
      ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit (c.allocaBase 0 + 8#64) 40 ∗ ptsToUninit (c.allocaBase 0 + 48#64) 272 by
    have h : ptsToUninit (c.allocaBase 0) 320 =
        (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit (c.allocaBase 0 + 8#64) 40 ∗ ptsToUninit (c.allocaBase 0 + 48#64) 272) := by
      rw [ptsToUninit_add (addr := c.allocaBase 0) (m := 48) (n := 272) (by decide),
          ptsToUninit_add (addr := c.allocaBase 0) (m := 8) (n := 40) (by decide), sepConj_assoc]
    exact Entails.of_eq h) with [hab0] as [hab0_8 [hab8_40 hab48_272]]
  iMaterialize hab8_40 as ⟨%ktail, %hktail, hktailMem⟩
  wp_steps
  iDestruct (show (ptsTo (c.allocaBase 0) .full (leBytes64 w) ∗ ptsTo (c.allocaBase 0 + 8#64) .full ktail) ⊢
      ptsTo (c.allocaBase 0) .full (leBytes64 w ++ ktail) by
    have ha := ptsTo_append (addr := c.allocaBase 0) (dq := .full) (bs1 := leBytes64 w) (bs2 := ktail) (by simp [hktail])
    simpa only [AtomSep.Pure.leBytes64_length] using Entails.of_eq ha.symm)
    with [hab0_8 hktailMem] as hkind
  v2_call_c 1 g1 g1 (prostDecodeErrorFromCallSpec m.Heap m.Block (c.allocaBase 0) .full (leBytes64 w ++ ktail)
      pa sa (32 + m.mallocStackNeed))
    (c.codecs.mergeExt.prost_err_from_ok (c.allocaBase 0) .full (leBytes64 w ++ ktail) pa sa)
    stack (dsimp only [prostDecodeErrorFromCallSpec]; exact hbds.2.2.1)
  dsimp only [prostDecodeErrorFromCallSpec]
  iSplitL [hkind hheap]
  · iSplit; · exact ⟨rfl, by have := c.hab0; omega, by simp [hktail], hpa72, hsa72⟩
    iFrame
  iIntros %boxPtr [hkind [hinner hheap]]
  iMod (forget_ptsTo (show (leBytes64 w ++ ktail).length = 48 by simp [hktail])) with [hkind] as hab0_48
  iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 boxPtr (leBytes64 w ++ ktail)
      (prostKindNonOwning_of_word ktail hktail htag_lt hw)) with [hinner] as herr
  wp_steps; wp_jump
  iApply (p063_err_drop_b25 c boxPtr sd (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) R hret)
  rw [ptsToUninit_add (addr := c.allocaBase 0) (m := 48) (n := 272) (by decide)]
  iFrame

private theorem p063_eof_b19 (sd : ProtoSessionData) (R : SepProp)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some (some sd)) ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
        c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ R)) ⊢
    c.wp 19 [.i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 hR]]]]]]
  iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.allocaBase 0 + 336#64) .full sd))
    with [hsd] as [%_hsd [hli htail]]
  iDestruct (show RustVecU8Own m.Block (c.allocaBase 0 + 336#64) .full sd.localIdentityPublic ⊢
      ∃ₛ liCap : Nat, ∃ₛ liBuf : BitVec 64,
        ⌜(c.allocaBase 0 + 336#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ liCap ∧
          liCap < 2 ^ 63 ∧ liBuf ≠ 0#64 ∧ liBuf.toNat + liCap ≤ 2 ^ 64⌝ ∗
        ptsTo (c.allocaBase 0 + 336#64) .full (leBytes64 (BitVec.ofNat 64 liCap)) ∗
        ptsTo ((c.allocaBase 0 + 336#64) + 8#64) .full (leBytes64 liBuf) ∗
        ptsTo (c.allocaBase 0 + 352#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        if liCap = 0 then emp
        else ptsTo liBuf .full sd.localIdentityPublic ∗
          ptsToUninit (liBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (liCap - sd.localIdentityPublic.length) ∗
          m.Block liBuf liCap by
    dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
    with [hli] as ⟨%liCap, %liBuf, %hliPure, hliCap, hliBuf, hliLen, hliRest⟩
  obtain ⟨_, hliLe, hli63, hliNe, hliBnd⟩ := hliPure
  -- Relocate tail320: ab 0 + 360 -> ab 0
  rw [show (c.allocaBase 0 + 336#64) + 0x18#64 = c.allocaBase 0 + 360#64 by bv_omega]
  iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0 + 360#64) (c.allocaBase 0) (by have := c.hab0; omega))
    with [htail] as ⟨%raw1, %hraw1, hraw1Src, hraw1Back⟩
  wp_steps
  rw [show c.allocaBase 0 + BitVec.ofNat 64 (336 + 8) = (c.allocaBase 0 + 336#64) + 8#64 by bv_omega]
  wp_steps
  p063_memcpy raw1 hraw1 (c.allocaBase 0) (c.allocaBase 0 + 360#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) hab0 hraw1Src hab0Mem
  wp_steps
  wp_branch hcmn; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hli63] at hcmn; cases hcmn
  iApplyWand hraw1Back hab0Mem as htail0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 liCap))) with [hliCap] as hu336
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length liBuf)) with [hliBuf] as hu344
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 sd.localIdentityPublic.length))) with [hliLen] as hu352
  iMod (forget_ptsTo hraw1) with [hraw1Src] as hu360
  iDestruct (show (ptsToUninit (c.allocaBase 0 + 336#64) 8 ∗ ptsToUninit (c.allocaBase 0 + BitVec.ofNat 64 (336 + 8)) 8 ∗
      ptsToUninit (c.allocaBase 0 + 352#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 360#64) 320) ⊢
      ptsToUninit (c.allocaBase 0 + 336#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 656#64) 24 by
    have sp := fun (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := a) (n := b) h
    have h1 : ptsToUninit (c.allocaBase 0 + 336#64) 344 =
        (ptsToUninit (c.allocaBase 0 + 336#64) 8 ∗ ptsToUninit (c.allocaBase 0 + BitVec.ofNat 64 (336 + 8)) 8 ∗
          ptsToUninit (c.allocaBase 0 + 352#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 360#64) 320) := by
      conv_lhs => rw [show (344 : Nat) = 8 + (8 + (8 + 320)) from rfl,
        sp (c.allocaBase 0 + 336#64) 8 _ (by decide), sp _ 8 _ (by decide), sp _ 8 _ (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq (h1.symm.trans (p063_u336_eq (c.allocaBase 0)))) with [hu336 hu344 hu352 hu360] as [hab336_320 hab656_24]
  -- B20: relocate tail320: ab 0 -> ab 0 + 336
  wp_steps
  iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0) (c.allocaBase 0 + 336#64) (by have := c.hab0; bv_omega))
    with [htail0] as ⟨%raw2, %hraw2, hraw2Src, hraw2Back⟩
  p063_memcpy raw2 hraw2 (c.allocaBase 0 + 336#64) (c.allocaBase 0) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) hab336_320 hraw2Src hab336Mem
  iApplyWand hraw2Back hab336Mem as htail336
  iMod (forget_ptsTo hraw2) with [hraw2Src] as hab0
  -- B27: write head to outPtr + 0..24, relocate tail320: ab 0 + 336 -> outPtr + 24
  wp_steps; wp_jump
  iDestruct (p063_split_out344 c.outPtr) with [hout] as [hout16 [hout16_8 hout24]]
  wp_steps
  iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0 + 336#64) (c.outPtr + 24#64) (by have := c.hout344; bv_omega))
    with [htail336] as ⟨%raw3, %hraw3, hraw3Src, hraw3Back⟩
  p063_memcpy raw3 hraw3 (c.outPtr + 24#64) (c.allocaBase 0 + 336#64) (have := c.hout344; bv_omega) (have := c.hab0; bv_omega) hout24 hraw3Src hout24Mem
  iApplyWand hraw3Back hout24Mem as htailOut
  iMod (forget_ptsTo hraw3) with [hraw3Src] as hab336_320
  wp_ret
  iApply (hret mcRet)
  rw [← alloca_join_688 (c.allocaBase 0), p063_u336_eq]
  iSplitR [hab0 hab320 hab336_320 hab656_24 hab680 hR]; swap; · iFrame
  dsimp only [PrevIterNextOutOwn]
  rw [sessionStructure_eq_head_tail320]
  iSplit; · exact c.hout344
  iSplitR [htailOut]; swap; · iExact htailOut
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]
  iExists liCap, liBuf
  iSplit; · exact ⟨by have := c.hout344; omega, hliLe, hli63, hliNe, hliBnd⟩
  iFrame

/-! ## 3. Key Validation (`B11..B14`) & Decode Loop (`B2..B10, B15..B17, B28`) -/

private theorem p063_key_b11 (rawBuf : BitVec 64) (dqSlice : Dfrac) (raw : List (BitVec 8))
    (physOut slotsOut : Nat) (R : SepProp)
    (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) (_hraw_cap : raw.length ≤ PROTO_LEN_CAP)
    (hret : ∀ (retV : BitVec 64) (pa sa : Nat), physOut ≤ pa → slotsOut ≤ sa →
      PrevIterNextOutOwn m.Block c.outPtr (some (decodeSessionStructureAt 100 raw)) ∗
        ptsTo rawBuf dqSlice raw ∗ m.Heap pa sa ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
        c.post [.i64 retV])
    (fuel : Nat) (sd : ProtoSessionData) (b0 : BitVec 8) (tail : List (BitVec 8))
    (paCur saCur : Nat) (key : BitVec 64) (bs1 : List (BitVec 8))
    (hlt : (b0 :: tail).length < fuel + 1)
    (hmax_sd : ssMaxVecLen sd + (b0 :: tail).length ≤ PROTO_LEN_CAP)
    (hpa_in : submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 (fuel + 1) sd (b0 :: tail) ≤ paCur)
    (hsa_in : submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 (fuel + 1) sd (b0 :: tail) ≤ saCur)
    (hpa_out : physOut ≤ paCur - submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 (fuel + 1) sd (b0 :: tail))
    (hsa_out : slotsOut ≤ saCur - submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 (fuel + 1) sd (b0 :: tail))
    (hres_eq : (decodeSubmessageLoop (mergeSessionStructureField 100) 0 (fuel + 1) sd (b0 :: tail)).map Prod.fst =
        decodeSessionStructureAt 100 raw)
    (hbs1_le : bs1.length ≤ raw.length) (hbs1_drop : bs1 = raw.drop (raw.length - bs1.length))
    (hdv : decodeVarint (b0 :: tail) = some (key, bs1))
    (ih : ∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (pa' sa' : Nat),
      cur'.length < fuel → cur'.length ≤ raw.length → cur' = raw.drop (raw.length - cur'.length) →
      ssMaxVecLen sd' + cur'.length ≤ PROTO_LEN_CAP →
      submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd' cur' ≤ pa' →
      submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd' cur' ≤ sa' →
      physOut ≤ pa' - submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd' cur' →
      slotsOut ≤ sa' - submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd' cur' →
      (decodeSubmessageLoop (mergeSessionStructureField 100) 0 fuel sd' cur').map Prod.fst =
        decodeSessionStructureAt 100 raw →
      (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd' ∗
        ProstBufCursorOwn (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
          (rawBuf + BitVec.ofNat 64 (raw.length - cur'.length)) cur' ∗
        ptsTo rawBuf dqSlice raw ∗ m.Heap pa' sa' ∗ R)) ⊢
      c.wp 2 [.i64 c.outPtr]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      c.cur rawBuf raw bs1 ∗
      ptsTo rawBuf dqSlice raw ∗ m.Heap paCur saCur ∗ R)) ⊢
    c.wp 11 [.i64 key, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
  have hdrop_len := decodeVarint_len_drop hdv
  have hbs1_lt_cur : bs1.length < (b0 :: tail).length := by omega
  iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
  wp_steps
  wp_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    p063_key_err 4 ((0x4#64 &&& 0xffffffffffff#64) ||| 0x8000000000000000#64)
      (iDestruct (Entails.of_eq (p063_split_ab320_8_8_304 (c.allocaBase 0))) with [hab0] as [hab0_8 [hab8_8 hab16_304]]; wp_steps; wp_jump)
      (iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length key)) with [hab8_8] as hab8_8)
    rw [p063_split_ab320_8_8_304]; iFrame
  wp_steps
  wp_branch hge6
  · have hge6' : 6#64 ≤ key &&& 0x7#64 := by
      simp only [AtomSep.conditionHolds_CS_subPState, decide_eq_true_eq] at hge6; exact BitVec.le_def.mpr (by bv_omega)
    have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32 hge6'
    p063_key_err 3 (9223372036854775811#64 : BitVec 64)
      (iDestruct (Entails.of_eq (p063_split_ab320_8_8_304 (c.allocaBase 0))) with [hab0] as [hab0_8 [hab8_8 hab16_304]]; wp_steps; wp_jump)
      (iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (key &&& 0x7#64))) with [hab8_8] as hab8_8)
    rw [p063_split_ab320_8_8_304]; iFrame
  have hlt6 : key &&& 0x7#64 < 6#64 := by
    simp only [AtomSep.conditionHolds_CS_subPState, decide_eq_false_iff_not] at hge6; exact BitVec.lt_def.mpr (by bv_omega)
  wp_steps
  wp_branch htag0
  · have hdk_n := decodeKey_none_of_tag0 hdv hhi32 hlt6 htag0
    p063_key_err 5 (((0x4#64 &&& 0xffffffffffff#64) ||| 0x8000000000000000#64) ||| 1#64)
      (wp_steps; wp_jump) skip
    iFrame
  obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32 hlt6 htag0
  simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
    hdk_s] at hpa_in hsa_in hpa_out hsa_out hres_eq
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hraw_bd hbs1_le hbs1_drop
  iDestruct (Entails.of_eq hsplit) with [hraw] as [hrawPre hrawSuf]
  have hpa_mf : ssMergeFieldPhys 100 sd (key.toNat / 8) wt bs1 ≤ paCur := by
    cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
    | none => simp only [hmf0] at hpa_in; omega
    | some p => simp only [hmf0] at hpa_in; omega
  have hsa_mf : ssMergeFieldSlots 100 sd (key.toNat / 8) wt bs1 ≤ saCur := by
    cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
    | none => simp only [hmf0] at hsa_in; omega
    | some p => simp only [hmf0] at hsa_in; omega
  wp_steps
  v2_call_c 5 g5 g1 (sessionStructureMergeFieldSpec m 100 (key.toNat / 8) wt (c.allocaBase 0 + 336#64)
      (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64) (rawBuf + BitVec.ofNat 64 (raw.length - bs1.length))
      dqSlice sd bs1 paCur saCur)
    (c.codecs.merge_field_ok 100 (key.toNat / 8) wt (c.allocaBase 0 + 336#64)
      (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64) (rawBuf + BitVec.ofNat 64 (raw.length - bs1.length))
      dqSlice sd bs1 paCur saCur)
    stack (dsimp only [sessionStructureMergeFieldSpec]; exact Nat.le_refl _)
  dsimp only [sessionStructureMergeFieldSpec]
  iSplitL [hsd hcur hrawSuf hheap]
  · iSplit
    · exact ⟨rfl, by rw [← htag_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]; omega,
        by rw [hwt_eq]; simp, rfl, rfl,
        htag1, htag29, by omega, by omega, by omega, by omega, hpa_mf, hsa_mf⟩
    iFrame
  iIntros %mfRet hmfPost
  cases hmf : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
  | some p =>
    rcases p with ⟨sd', bs2⟩; dsimp only
    iDestruct hmfPost as ⟨%paNext, %saNext, %hmfPure, hsd', hcur', hrawSuf', hheap'⟩
    obtain ⟨hmf_ret, hpaN, hsaN⟩ := hmfPure; subst hmf_ret
    wp_steps
    wp_branch hz0; swap; · exfalso; revert hz0; decide
    obtain ⟨⟨kDrop, hkDrop_le, hbs2_drop1⟩, hmax_sd'⟩ := mergeSessionStructureField_some_drop hmf
    have hbs2_le1 : bs2.length ≤ bs1.length := by rw [hbs2_drop1]; simp
    have hbs2_drop1' : bs2 = bs1.drop (bs1.length - bs2.length) := by
      rw [hbs2_drop1]; simp [Nat.sub_sub_self hkDrop_le]
    obtain ⟨hbs2_le, hbs2_drop⟩ := drop_chain hbs1_le hbs1_drop hbs2_le1 hbs2_drop1'
    simp only [hmf] at hpa_in hsa_in hpa_out hsa_out hres_eq
    rw [show raw.length - bs1.length + (bs1.length - bs2.length) = raw.length - bs2.length by omega]
    iDestruct (Entails.of_eq hsplit.symm) with [hrawPre hrawSuf'] as hraw
    iApply (ih sd' bs2 paNext saNext (by omega) hbs2_le hbs2_drop (by omega)
      (by omega) (by omega) (by omega) (by omega) hres_eq)
    iFrame
  | none =>
    dsimp only; simp only [hmf, Option.map_none] at hres_eq hpa_out hsa_out
    iDestruct hmfPost as ⟨%sdErr, %paErr, %saErr, %hmfPure, hsdErr, hbp, hab320, hrawSuf', herr, hheap'⟩
    obtain ⟨hpaE, hsaE⟩ := hmfPure
    wp_steps
    wp_branch hz0
    · iDestruct (prostDecodeErrLe_peek_nz m.Block 3 mfRet) with [herr] as [%herr_nz herr]
      exfalso; exact herr_nz (beq_iff_eq.mp hz0)
    wp_steps; wp_jump
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (c.allocaBase 0 + 320#64))) with [hbp] as hab680
    iDestruct (Entails.of_eq hsplit.symm) with [hrawPre hrawSuf'] as hraw
    iApply (p063_err_drop_b25 c mfRet sdErr paErr saErr (ptsTo rawBuf dqSlice raw ∗ R) fun rv => by
      rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
      iApply (hret rv paErr saErr (by omega) (by omega)); iFrame)
    iFrame

private theorem p063_loop_b2 (rawBuf : BitVec 64) (dqSlice : Dfrac)
    (raw : List (BitVec 8)) (physOut slotsOut : Nat) (R : SepProp)
    (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) (hraw_cap : raw.length ≤ PROTO_LEN_CAP)
    (hret : ∀ retV pa sa, physOut ≤ pa → slotsOut ≤ sa →
      PrevIterNextOutOwn m.Block c.outPtr (some (decodeSessionStructureAt 100 raw)) ∗
        ptsTo rawBuf dqSlice raw ∗ m.Heap pa sa ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
        c.post [.i64 retV]) :
    ∀ (fuel : Nat) (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ raw.length →
      cur = raw.drop (raw.length - cur.length) →
      ssMaxVecLen sd + cur.length ≤ PROTO_LEN_CAP →
      submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ≤ paCur →
      submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ≤ saCur →
      physOut ≤ paCur - submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur →
      slotsOut ≤ saCur - submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur →
      (decodeSubmessageLoop (mergeSessionStructureField 100) 0 fuel sd cur).map Prod.fst =
        decodeSessionStructureAt 100 raw →
      (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
        c.cur rawBuf raw cur ∗
        ptsTo rawBuf dqSlice raw ∗ m.Heap paCur saCur ∗ R)) ⊢
      c.wp 2 [.i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  have hbp8 : (c.allocaBase 0 + 680#64).toNat + 8 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hsl16 : (c.allocaBase 0 + 320#64).toNat + 16 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro sd cur paCur saCur hlt hcur_le hdrop hmax_sd hpa_in hsa_in hpa_out hsa_out hres_eq
    have hcur_lt64 : cur.length < 2 ^ 64 := by have := proto_cap_lt64 hraw_cap; omega
    cases cur with
    | nil =>
      simp only [List.length_nil, decodeSubmessageLoop, Nat.le_refl, ↓reduceIte, Option.map_some,
        submessageLoopPhys, submessageLoopSlots, Nat.sub_zero] at hres_eq hpa_out hsa_out ⊢
      iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%_hc [hbp [hs0 hs1]]]
      wp_steps
      rw [show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
      wp_steps
      wp_branch hze; swap; · exfalso; revert hze; decide
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (c.allocaBase 0 + 320#64))) with [hbp] as hab680
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (rawBuf + BitVec.ofNat 64 (raw.length - 0)))) with [hs0] as hu320
      iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length 0#64)) with [hs1] as hu328
      iApply (p063_eof_b19 c sd (ptsTo rawBuf dqSlice raw ∗ m.Heap paCur saCur ∗ R) fun rv => by
        rw [hres_eq]; iStart as [ho [ha [hr [hh hR]]]]; iApply (hret rv paCur saCur hpa_out hsa_out); iFrame)
      rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (addr := c.allocaBase 0 + 320#64) (by decide),
          show (c.allocaBase 0 + 320#64) + 8#64 = c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) by bv_omega]
      iFrame
    | cons b0 tail =>
      have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
      have hpa_ve : varintErrPhys ≤ paCur := by
        simp only [submessageLoopPhys, hnle, ↓reduceIte] at hpa_in
        cases hd : decodeKey (b0 :: tail) with
        | none => simp only [hd] at hpa_in; omega
        | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
      have hsa_ve : varintErrSlots ≤ saCur := by
        simp only [submessageLoopSlots, hnle, ↓reduceIte] at hsa_in
        cases hd : decodeKey (b0 :: tail) with
        | none => simp only [hd] at hsa_in; omega
        | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
      -- Key validation & merge_field handler at B11 (factored into `p063_key_b11`)
      have hkey_b11 := fun (key : BitVec 64) (bs1 : List (BitVec 8))
          (hbs1_le : bs1.length ≤ raw.length) (hbs1_drop : bs1 = raw.drop (raw.length - bs1.length))
          (hdv : decodeVarint (b0 :: tail) = some (key, bs1)) =>
        p063_key_b11 c rawBuf dqSlice raw physOut slotsOut R hraw_bd hraw_cap hret
          fuel sd b0 tail paCur saCur key bs1 hlt hmax_sd hpa_in hsa_in hpa_out hsa_out hres_eq
          hbs1_le hbs1_drop hdv ih
      have herr_b25 : ∀ (errPtr : BitVec 64), decodeVarint (b0 :: tail) = none →
          (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
            ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
            SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
            ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗
            ProstDecodeErr0Own m.Block errPtr ∗ ptsTo rawBuf dqSlice raw ∗
            m.Heap (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) ∗ R)) ⊢
          c.wp 25 [.i64 errPtr, .i64 c.outPtr] := fun errPtr hdv => by
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
          hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
        unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
        iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [herr [hraw [hheap hR]]]]]]]]]
        iDestruct (prostDecodeErrLe_of_err0 m.Block 3 errPtr) with [herr] as herr3
        iApply (p063_err_drop_b25 c errPtr sd (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          (ptsTo rawBuf dqSlice raw ∗ R) fun rv => by
            rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
            iApply (hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) (by omega) (by omega)); iFrame)
        iFrame
      -- Non-empty step: B2 -> B3 -> fast1 (B4 -> B10 -> B11) vs multi-byte (B5/B6 -> B7/B16)
      iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%_hc [hbp [hs0 hs1]]]
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dqSlice) hraw_cap hraw_bd hcur_le hdrop
      dsimp only [AtomSep.ptsToU8] at hcons_bs
      rw [show rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length) + 1#64 =
          rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length + 1) by bv_omega] at hcons_bs
      iDestruct (Entails.of_eq hcons_bs) with [hraw] as [hpre [hb0 hsuf]]
      wp_steps
      rw [show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
      wp_steps
      wp_branch hze; · exfalso; exact absurd ((ofNat64_eq_zero_iff hcur_lt64).mp hze) (by simp)
      wp_steps
      wp_branch hmsb
      · -- Multi-byte varint: B5 -> B7 (slice) or B6 -> B7/B16 (slow)
        iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hsuf] as hraw
        have hne_cur : b0 :: tail ≠ [] := List.cons_ne_nil _ _
        have hslice_b7 : (11 ≤ (b0 :: tail).length ∨ ((b0 :: tail).getLast hne_cur).getLsbD 7 = false) →
            (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
              SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
              ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
              ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length))) ∗
              ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length)) ∗
              ptsTo rawBuf dqSlice raw ∗ m.Heap paCur saCur ∗ R)) ⊢
            c.wp 7 [.i64 (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length)),
                 .i64 (BitVec.ofNat 64 (b0 :: tail).length), .i64 (c.allocaBase 0 + 320#64), .i64 c.outPtr] := by
          dsimp only [P063Ctx.wp]
          intro hcond
          iStart as [#hctx [hout [hab0 [hsd [hbp [hs0 [hs1 [hraw [hheap hR]]]]]]]]]
          iDestruct (show ptsToUninit (c.allocaBase 0) 320 ⊢
              ptsToUninit (c.allocaBase 0) 24 ∗ ptsToUninit (c.allocaBase 0 + 24#64) 296 from
            Entails.of_eq (ptsToUninit_add (addr := c.allocaBase 0) (m := 24) (n := 296) (by decide)))
            with [hab0] as [hab24 hab296]
          wp_steps
          v2_call_c 6 g3 g0 (subDecodeVarintSliceSpec m (c.allocaBase 0) rawBuf dqSlice raw (b0 :: tail) paCur saCur)
            (sub_decode_varint_slice_ok c.codecs.mergeExt.prost (c.allocaBase 0) rawBuf dqSlice raw (b0 :: tail) paCur saCur)
            stack (dsimp only [subDecodeVarintSliceSpec, decodeVarintSliceSpec]; exact hbds.1)
          dsimp only [subDecodeVarintSliceSpec]
          iSplitL [hab24 hraw hheap]
          · iSplit; · exact ⟨rfl, rfl, rfl, ⟨hne_cur, hcond⟩, hcur_le, hdrop, hraw_cap, by have := c.hab0; omega, hraw_bd, hpa_ve, hsa_ve⟩
            iFrame
          iIntros hdvPost
          cases hdv : decodeVarint (b0 :: tail) with
          | some p =>
            rcases p with ⟨key, bs1⟩; dsimp only
            iDestruct hdvPost as [htag [hkey [hadv [hraw hheap]]]]
            iDestruct (Entails.of_eq (ptsToU64_eq_u32_pair (c.allocaBase 0) 0#64)) with [htag] as [htag0 htag4]
            dsimp only [ptsToU32, ptsToU64]
            wp_steps
            wp_branch hbit; · exfalso; revert hbit; decide
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
              slice_varint_cursor_advance_u64 hraw_cap hbp8 hsl16 hraw_bd hcur_le hdrop hdv
            wp_steps
            wp_branch hcc; · exfalso; exact absurd (by simpa using hcc) hnlt
            wp_steps; wp_jump
            have h328_eq : c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 := by bv_omega
            rw [h328_eq]; generalize h320Eq : c.allocaBase 0 + 320#64 = s320
            wp_steps; wp_jump; subst h320Eq
            iMod (show (ptsTo (c.allocaBase 0) .full (leBytes32 (BitVec.truncate 32 0#64)) ∗
                ptsTo (c.allocaBase 0 + 4#64) .full (leBytes32 (BitVec.truncate 32 (0#64 >>> 32))) ∗
                ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 key) ∗
                ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 ((b0 :: tail).length - bs1.length)))) ⊢
                |==> ptsToUninit (c.allocaBase 0) 24 from
              p063_forget_ab24 (c.allocaBase 0) 0#64 key _ (AtomSep.Pure.leBytes64_length _))
              with [htag0 htag4 hkey hadv] as hab24
            iDestruct (show (ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
                ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length + ((b0 :: tail).length - bs1.length)))) ∗
                ptsTo (c.allocaBase 0 + 320#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length - BitVec.ofNat 64 ((b0 :: tail).length - bs1.length)))) ⊢
                c.cur rawBuf raw bs1 by
              simp only [List.length_cons]
              iStart as [x0 [x1 x2]]; iApply (hcur_adv); dsimp only [ptsToU64]; iFrame) with [hbp hs0 hs1] as hcur
            iApply (hkey_b11 key bs1 hbs1_le hbs1_drop hdv)
            rw [ptsToUninit_add (addr := c.allocaBase 0) (m := 24) (n := 296) (by decide)]
            iFrame
          | none =>
            dsimp only
            iDestruct hdvPost as ⟨%boxPtr, %pad8, %hp, htag, hbox, hpad, herr, hraw, hheap⟩
            obtain ⟨hpad8, _⟩ := hp
            iDestruct (Entails.of_eq (ptsToU64_eq_u32_pair (c.allocaBase 0) 1#64)) with [htag] as [htag0 htag4]
            dsimp only [ptsToU32, ptsToU64]
            wp_steps
            wp_branch hbit; swap; · exfalso; revert hbit; decide
            wp_steps; wp_jump
            iMod (p063_forget_ab24 (c.allocaBase 0) 1#64 boxPtr pad8 hpad8)
              with [htag0 htag4 hbox hpad] as hab24
            iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (c.allocaBase 0 + 320#64))) with [hbp] as hab680
            iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length)))) with [hs0] as hu320
            iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 (b0 :: tail).length))) with [hs1] as hu328
            iApply (herr_b25 boxPtr hdv)
            rw [ptsToUninit_add (addr := c.allocaBase 0) (m := 24) (n := 296) (by decide),
                show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (addr := c.allocaBase 0 + 320#64) (by decide),
                show (c.allocaBase 0 + 320#64) + 8#64 = c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) by bv_omega]
            iFrame
        wp_steps
        wp_branch hhi10
        · have h11 : 11 ≤ (b0 :: tail).length := by
            have hlt10 : 10#64 < BitVec.ofNat 64 (b0 :: tail).length := by simpa using hhi10
            have := BitVec.lt_def.mp hlt10; bv_omega
          iApply (hslice_b7 (Or.inl h11)); iFrame
        · have hlast := ptsTo_sub_last_u8 (dq := dqSlice) hne_cur hraw_cap hraw_bd hcur_le hdrop
          dsimp only [AtomSep.ptsToU8] at hlast
          iDestruct (Entails.of_eq hlast) with [hraw] as [hpreL hmidL hlastB]
          wp_steps
          wp_branch hlast_msb
          · -- Slow varint path: B16 -> B11 (some) or B17 -> B25 (none)
            iDestruct (Entails.of_eq hlast.symm) with [hpreL hmidL hlastB] as hraw
            iDestruct (show (ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
                ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length))) ∗
                ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length))) ⊢
                ProstBufCursorOwn (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
                  (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length)) (b0 :: tail) by
              dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
              rw [show (c.allocaBase 0 + 320#64) + 8#64 = c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) by bv_omega]
              iStart as [a [b d]]; iSplit; · exact ⟨hbp8, hsl16, by bv_omega⟩
              iFrame) with [hbp hs0 hs1] as hcur
            wp_steps
            v2_call_c 0 g1 g2 (subDecodeVarintSlowSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
                rawBuf dqSlice raw (b0 :: tail) paCur saCur)
              (sub_decode_varint_slow_ok c.codecs.mergeExt (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
                rawBuf dqSlice raw (b0 :: tail) paCur saCur)
              stack (dsimp only [subDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; exact hbds.2.1)
            dsimp only [subDecodeVarintSlowSpec]
            iSplitL [hcur hraw hheap]
            · iSplit; · exact ⟨rfl, hcur_le, hdrop, hraw_cap, hraw_bd, hpa_ve, hsa_ve⟩
              iFrame
            iIntros %r0 %r1 hdvPost
            cases hdv : decodeVarint (b0 :: tail) with
            | some p =>
              rcases p with ⟨key, bs1⟩; dsimp only
              iDestruct hdvPost as [%hp [hcur [hraw hheap]]]
              obtain ⟨hr0, hr1, hbs1_le, hbs1_drop⟩ := hp; subst r0 r1
              wp_steps
              wp_branch hb0; swap; · exfalso; revert hb0; decide
              iApply (hkey_b11 key bs1 hbs1_le hbs1_drop hdv); iFrame
            | none =>
              dsimp only
              iDestruct hdvPost as [%hp [hbp [hsl [hraw [herr hheap]]]]]
              obtain ⟨hr0, _⟩ := hp; subst r0
              wp_steps
              wp_branch hb0; · exfalso; revert hb0; decide
              wp_steps; wp_jump
              dsimp only [ptsToU64]
              iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (c.allocaBase 0 + 320#64))) with [hbp] as hab680
              iMod (forget_sliceRef (c.allocaBase 0 + 320#64)
                (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length + min 10 (b0 :: tail).length))
                ((b0 :: tail).length - min 10 (b0 :: tail).length)) with [hsl] as hab320
              iApply (herr_b25 r1 hdv)
              iFrame
          · iDestruct (Entails.of_eq hlast.symm) with [hpreL hmidL hlastB] as hraw
            have hlast7 : ((b0 :: tail).getLast hne_cur).getLsbD 7 = false := by
              simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
                show (31 : Nat) < 64 by decide, show (31 : Nat) < 32 by decide,
                decide_true, Bool.true_and] at hlast_msb
              exact hlast_msb
            iApply (hslice_b7 (Or.inr hlast7)); iFrame
      · -- Fast 1-byte varint: B4 -> B10 -> B11
        have hdv := decodeVarint_fast1 (rest := tail) hmsb
        iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hsuf] as hraw
        wp_steps; wp_jump
        have h328_eq : c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 := by bv_omega
        rw [h328_eq]; generalize h320Eq : c.allocaBase 0 + 320#64 = s320
        wp_steps; wp_jump; subst h320Eq
        obtain ⟨htail_le, htail_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hraw_cap hbp8 hsl16 hraw_bd hcur_le hdrop
        iDestruct (show (ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
            ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length + 1))) ∗
            ptsTo (c.allocaBase 0 + 320#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length - 1#64))) ⊢
            c.cur rawBuf raw tail by
          simp only [List.length_cons]
          iStart as [x0 [x1 x2]]; iApply (hcur_adv); dsimp only [ptsToU64]; iFrame) with [hbp hs0 hs1] as hcur
        iApply (hkey_b11 (b0.signExtend 64) tail htail_le htail_drop hdv)
        iFrame

/-! ## 4. Top-Level `AbiCallOk` Contract (`P063`) -/

end P063Proofs

private theorem p063_noGot : protoRecPrevIterNextMachCFG.gotTargets = [] := by decide +kernel
private theorem p063_entry0 : protoRecPrevIterNextMachCFG.entryOff = 0 := by decide +kernel
private theorem p063_chkShape :
    VDec.V2.checkFnCallSpecShape protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
      g2 g1 = true := by decide +kernel

private theorem p063_split688 (a : BitVec 64) :
    ptsToUninit a 688 ⊢
      (ptsToUninit a 320 ∗ ptsToUninit (a + 320#64) 16 ∗
        ptsToUninit (a + 336#64) 16 ∗ ptsToUninit (a + 352#64) 16 ∗
        ptsToUninit (a + 368#64) 8 ∗ ptsToUninit (a + 376#64) 16 ∗
        ptsToUninit (a + 392#64) 8 ∗ ptsToUninit (a + 400#64) 16 ∗
        ptsToUninit (a + 416#64) 8 ∗ ptsToUninit (a + 424#64) 16 ∗
        ptsToUninit (a + 440#64) 8 ∗ ptsToUninit (a + 448#64) 16 ∗
        ptsToUninit (a + 464#64) 8 ∗ ptsToUninit (a + 472#64) 16 ∗
        ptsToUninit (a + 488#64) 96 ∗ ptsToUninit (a + 584#64) 8 ∗
        ptsToUninit (a + 592#64) 40 ∗ ptsToUninit (a + 632#64) 8 ∗
        ptsToUninit (a + 640#64) 24 ∗ ptsToUninit (a + 664#64) 8 ∗
        ptsToUninit (a + 672#64) 8 ∗ ptsToUninit (a + 680#64) 8) := by
  have sp := fun (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := a) (n := b) h
  refine Entails.of_eq ?_
  conv_lhs => rw [show (688 : Nat) = 320 + (16 + (16 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (96 + (8 + (40 + (8 + (24 + (8 + (8 + 8)))))))))))))))))))) from rfl]
  repeat (conv_lhs => rw [sp _ _ _ (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem p063_pack_b1_ss (blk : BitVec 64 → Nat → SepProp)
    (a : BitVec 64) (hab0 : a.toNat + 688 ≤ 2 ^ 64)
    (tail96 tail40 tail24 : List (BitVec 8))
    (ht96 : tail96.length = 96) (ht40 : tail40.length = 40) (ht24 : tail24.length = 24) :
    (ptsTo (a + 336#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 344#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 352#64) .full (leBytes128 0#128) ∗
      ptsTo (a + 368#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 376#64) .full (leBytes128 0#128) ∗
      ptsTo (a + 392#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 400#64) .full (leBytes128 0#128) ∗
      ptsTo (a + 416#64) .full (leBytes64 (BitVec.zeroExtend 64 (8#32 : BitVec 32))) ∗
      ptsTo (a + 424#64) .full (leBytes128 0#128) ∗
      ptsTo (a + 440#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 448#64) .full (leBytes128 0#128) ∗
      ptsTo (a + 464#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 472#64) .full (leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0)) ∗
      ptsTo (a + 488#64) .full tail96 ∗
      ptsTo (a + 584#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 592#64) .full tail40 ∗
      ptsTo (a + 632#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 640#64) .full tail24 ∗
      ptsTo (a + 664#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 672#64) .full (leBytes64 0#64)) ⊢
    SessionStructureOwn blk (a + 336#64) .full emptySessionData := by
  have hzero128 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  have hb_sp : ∀ k : Nat, k ≤ 672 → (a + BitVec.ofNat 64 k).toNat + 16 ≤ 2 ^ 64 := fun k hk => by bv_omega
  iStart as [h336 [h344 [h352 [h368 [h376 [h392 [h400 [h416 [h424 [h440 [h448 [h464 [h472 [ht96p [h584 [ht40p [h632 [ht24p [h664 h672]]]]]]]]]]]]]]]]]]]
  rw [hzero128, cst16_off4e0_le128]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 352#64) 0#64 0#64 (hb_sp 352 (by decide)))) with [h352] as [p352 p360]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 376#64) 0#64 0#64 (hb_sp 376 (by decide)))) with [h376] as [p376 p384]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 400#64) 0#64 0#64 (hb_sp 400 (by decide)))) with [h400] as [p400 p408]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 424#64) 0#64 0#64 (hb_sp 424 (by decide)))) with [h424] as [p424 p432]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 448#64) 0#64 0#64 (hb_sp 448 (by decide)))) with [h448] as [p448 p456]
  iDestruct (Entails.of_eq (ptsTo_pair64_split (a + 472#64) 0#64 vecNoneNicheWord (hb_sp 472 (by decide)))) with [h472] as [p472 p480]
  have hpack_ss := pack_empty_session_structure blk (a + 336#64) tail96 tail40 tail24 (by bv_omega) ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hpack_ss
  iApply (hpack_ss)
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl,
    show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl]
  iFrame

section P063Proofs2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P063Ctx (ctx := ctx) m)

private theorem p063_b1_tail (w4e0 : BitVec 128)
    (e01 e02 e03 e04 e05 e06 e07 e08 e09 e10 e11 e12 e13 e14 e15 e16
     f01 f02 f03 f04 f05 f06 f07 f08 f09 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
     g01 g02 : Val) (Frame : SepProp)
    (hk : (□ ctx ∗ (ptsTo (c.allocaBase 0 + 336#64) .full (leBytes64 0#64) ∗
        ptsTo (c.allocaBase 0 + 344#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 392#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 440#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 464#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 472#64) .full (leBytes128 w4e0) ∗
        ptsTo (c.allocaBase 0 + 584#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (c.allocaBase 0 + 632#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (c.allocaBase 0 + 664#64) .full (leBytes64 0#64) ∗
        ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗ Frame)) ⊢
      c.wp 2 [.i64 c.outPtr]) :
    (□ ctx ∗ (ptsToUninit (c.allocaBase 0 + 336#64) 16 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 392#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 440#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 464#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 472#64) 16 ∗
      ptsToUninit (c.allocaBase 0 + 584#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 632#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 664#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ Frame)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (p063Cfg m) c.allocaBase
      (GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1.ops.drop 46)
      [.v128 w4e0, e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13, e14, e15, e16,
       .i64 18446744073709551615#64, .i32 1#32,
       f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
       .i64 c.outPtr, g01, g02]
      (fun env' => VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (p063Cfg m)
        (fun nextBid nextArgs => wpBlock onExit (p063Cfg m) protoRecPrevIterNextIR c.allocaBase c.post nextBid nextArgs c.tailPost)
        c.post GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1.term env'
        protoRecPrevIterNextIR.allocas c.allocaBase c.tailPost) := by
  dsimp only [GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1, List.drop]
  iStart as [#hctx [hab336 [hab368 [hab392 [hab440 [hab464 [hab472 [hab584 [hab632 [hab664 [hab680 hfr]]]]]]]]]]]
  rw [show (472#64 : BitVec 64) = BitVec.ofNat 64 (336 + 136) from rfl,
      show (680#64 : BitVec 64) = BitVec.ofNat 64 (688 + 18446744073709551608) from rfl]
  wp_steps; wp_jump
  rw [show BitVec.ofNat 64 (336 + 8) = 344#64 from rfl,
      show BitVec.ofNat 64 (336 + 136) = 472#64 from rfl,
      show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
  iApply (hk); iFrame

/-- Top-level `0-sorry` VDec V2 contract for `P063` `PreviousSessionStates::next` (`145` instructions). -/
private theorem p063_b1_init_ok
    (hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac) (raw : List (BitVec 8))
    (Frame : SepProp)
    (hk2 : (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
        ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
        ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
        ptsToUninit (c.allocaBase 0) 320 ∗
        ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 rawBuf) ∗
        ptsTo (c.allocaBase 0 + 328#64) .full (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full emptySessionData ∗
        ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗ Frame)) ⊢
      c.wp 2 [.i64 c.outPtr]) :
    (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 curPtr) ∗
      ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
      ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsToUninit (c.allocaBase 0) 688 ∗ Frame)) ⊢
    c.wp 1 [.i64 curPtr, .i64 iterPtr, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  iStart as [#hctx [hit0 [heBuf [heLen [hab0Mem hfr]]]]]
  iDestruct (hro4e0) with [#hctx] as #h4e0
  iDestruct (cst16_off4e0_extract pl) with [#h4e0] as h4e0Bytes
  generalize hraw4e0 : cst16_off4e0Atom.bytes = raw4e0
  have hraw4e0_len : raw4e0.length = 16 := by rw [← hraw4e0]; decide
  have hsym7 : (p063Cfg m).symAddr 7 = pl.atomAddr cst16_off4e0AtomId := by
    dsimp only [p063Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, protoRecPrevIterNextMachCFG]
    exact BitVec.add_zero _
  iDestruct (p063_split688 (c.allocaBase 0)) with [hab0Mem] as
    [hab0_320 [hab320 [hab336 [hab352 [hab368 [hab376 [hab392 [hab400 [hab416 [hab424 [hab440 [hab448 [hab464 [hab472 [hab488 [hab584 [hab592 [hab632 [hab640 [hab664 [hab672 hab680]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hab488 as ⟨%tail96, %ht96, htail96⟩
  iMaterialize hab592 as ⟨%tail40, %ht40, htail40⟩
  iMaterialize hab640 as ⟨%tail24, %ht24, htail24⟩
  iDestruct (Entails.rfl) with [hfr hab0_320 htail96 htail40 htail24] as hfr0
  iDestruct (Entails.rfl) with [h4e0Bytes hab336 hab368 hab392 hab440 hab464 hab472 hab584 hab632 hab664 hab680] as hfrB
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rw [show curPtr + BitVec.ofNat 64 (8 + 8) = (curPtr + 8#64) + 8#64 by bv_omega]
  generalize hcur8Eq : curPtr + 8#64 = cur8
  rw [show (376#64 : BitVec 64) = BitVec.ofNat 64 (336 + 40) from rfl,
      show (424#64 : BitVec 64) = BitVec.ofNat 64 (336 + 88) from rfl]
  wp_steps
  iDestruct hfrB as [h4e0Bytes [hab336 [hab368 [hab392 [hab440 [hab464 [hab472 [hab584 [hab632 [hab664 hab680]]]]]]]]]]
  rw [hsym7]
  wp_step
  generalize hw4e0 : word128OfBytesLE raw4e0 0 = w4e0
  iClear h4e0Bytes
  iApply (p063_b1_tail c w4e0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Frame := (Frame ∗ ptsToUninit (c.allocaBase 0) 320 ∗
        ptsTo (c.allocaBase 0 + 488#64) .full tail96 ∗
        ptsTo (c.allocaBase 0 + 592#64) .full tail40 ∗
        ptsTo (c.allocaBase 0 + 640#64) .full tail24) ∗
      ptsTo cur8 dqSlice (leBytes64 rawBuf) ∗
      ptsTo (cur8 + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
      ptsTo (c.allocaBase 0 + 416#64) .full (leBytes64 (BitVec.zeroExtend 64 8#32)) ∗
      ptsTo (c.allocaBase 0 + 672#64) .full (leBytes64 0#64) ∗
      ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 rawBuf) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsTo (c.allocaBase 0 + 352#64) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (336 + 40)) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + 400#64) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (336 + 88)) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + 448#64) .full (leBytes128 0#128)) (by
    subst hw4e0; subst hcur8Eq; subst hraw4e0
    iStart as [#hctx [h336 [h344 [h368 [h392 [h440 [h464 [h472 [h584 [h632 [h664 [h680 hrest]]]]]]]]]]]]
    iDestruct hrest as [[hfr [hab0_320 [htail96 [htail40 htail24]]]] [heBuf [heLen [hit0 [h416 [h672 [h320 [h328 [h352 [h376 [h400 [h424 h448]]]]]]]]]]]]
    rw [show BitVec.ofNat 64 (320 + 8) = 328#64 from rfl,
        show BitVec.ofNat 64 (336 + 40) = 376#64 from rfl,
        show BitVec.ofNat 64 (336 + 88) = 424#64 from rfl]
    iApply (hk2)
    iFrame
    iApply (p063_pack_b1_ss m.Block (c.allocaBase 0) c.hab0 tail96 tail40 tail24 ht96 ht40 ht24)
    iFrame))
  iFrame

private theorem p063_cons_b1
    (hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac)
    (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (eCap physAvail slotsAvail : Nat)
    (_hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (_hc63 : eCap < 2 ^ 63)
    (_hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hbnd_sl : raw.length ≤ PROTO_LEN_CAP)
    (hpa_in : prevSessionDecodePhys raw ≤ physAvail)
    (hsa_in : prevSessionDecodeSlots raw ≤ slotsAvail)
    (kEnd : ∀ (rv : List VDec.IR.Val) (pa sa : Nat),
      physAvail - prevSessionDecodePhys raw ≤ pa → slotsAvail - prevSessionDecodeSlots raw ≤ sa →
      (PrevIterNextOutOwn m.Block c.outPtr (some (decodeSessionStructureAt 100 raw)) ∗
        ptsTo rawBuf dqSlice raw ∗ m.Heap pa sa ∗ ptsToUninit (c.allocaBase 0) 688 ∗
        (ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
          ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
          ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
          ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
          ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
          (if eCap = 0 then emp else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
          RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest)) ⊢
      c.post rv) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsTo iterPtr .full (leBytes64 curPtr) ∗
      ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
      ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
      ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
      ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsTo rawBuf dqSlice raw ∗
      (if eCap = 0 then emp
       else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
      RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (c.allocaBase 0) 688)) ⊢
    c.wp 1 [.i64 curPtr, .i64 iterPtr, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  iStart as [#hctx [hout [hit0 [hit1 [heCap [heBuf [heLen [hraw [hbufRest [hrest [hheap hab0Mem]]]]]]]]]]]
  iApply (p063_b1_init_ok c hro4e0 iterPtr curPtr rawBuf dqSlice raw
    (ptsToUninit c.outPtr 344 ∗
      ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
      ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
      ptsTo rawBuf dqSlice raw ∗
      (if eCap = 0 then emp
       else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
      RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest ∗
      m.Heap physAvail slotsAvail)
    (by
      iStart as [#hctx [hit0 [heBuf [heLen [hab0_320 [hab320 [hab328 [hss [hab680 [hout [hit1 [heCap [hraw [hbufRest [hrest hheap]]]]]]]]]]]]]]]
      iApply (p063_loop_b2 c rawBuf dqSlice raw (physAvail - prevSessionDecodePhys raw)
        (slotsAvail - prevSessionDecodeSlots raw)
        (ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
          ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
          ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
          ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
          ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
          (if eCap = 0 then emp else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
          RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest)
        (by omega) hbnd_sl (fun retV pa sa => kEnd [.i64 retV] pa sa)
        (raw.length + 1) emptySessionData raw physAvail slotsAvail
        (Nat.lt_succ_self _) (Nat.le_refl _) (by simp)
        (by change 0 + raw.length ≤ PROTO_LEN_CAP; omega)
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) rfl)
      iSplitL []; · iExact #hctx
      iSplitL [hout]; · iExact hout
      iSplitL [hab0_320]; · iExact hab0_320
      iSplitL [hss]; · iExact hss
      iSplitR [hit0 hit1 heCap heBuf heLen hraw hbufRest hrest hheap]
      · dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
        simp only [Nat.sub_self, BitVec.add_zero]
        iSplit; · exact ⟨by have := c.hab0; bv_omega, by have := c.hab0; bv_omega, by omega⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; iFrame
      · iFrame))
  iFrame

end P063Proofs2

public section

theorem previous_session_states_next_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (outPtr iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (slice : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (_hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr prevSessionStatesNextAtom.id) ctx
      (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off4e0 hpl))
  have hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl :=
    Entails.trans _hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded prevSessionStatesNextAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers prevSessionStatesNextAtom.id off))
  let callSpec : CallSpec :=
    { sig := { argLocs := g2, retLocs := g1, stackNeed := prevNextStackNeed m }
      pre := fun args =>
        ⌜CallSpec.a64 args 0 = outPtr ∧ CallSpec.a64 args 1 = iterPtr ∧
          outPtr.toNat + 344 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64 ∧
          24 * slice.length < 2 ^ 63 ∧ curPtr.toNat + 24 * slice.length ≤ 2 ^ 64 ∧
          PrevNextBounded slice ∧ prevNextPhys slice ≤ physAvail ∧ prevNextSlots slice ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 344 ∗
        ptsToU64 iterPtr .full curPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 (24 * slice.length)) ∗
        RustVecU8SliceOwn m.Block curPtr dqSlice slice ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        ∃ₛ pa : Nat, ∃ₛ sa : Nat,
          ⌜physAvail - prevNextPhys slice ≤ pa ∧ slotsAvail - prevNextSlots slice ≤ sa⌝ ∗
          (match slice with
           | [] => PrevIterNextOutOwn m.Block outPtr none ∗
               ptsToU64 iterPtr .full curPtr ∗
               ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 (24 * slice.length)) ∗
               RustVecU8SliceOwn m.Block curPtr dqSlice []
           | raw :: rest =>
               PrevIterNextOutOwn m.Block outPtr (some (decodeSessionStructureAt 100 raw)) ∗
               ptsToU64 iterPtr .full (curPtr + 24#64) ∗
               ptsToU64 (iterPtr + 8#64) .full (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length)) ∗
               RustVecU8Own m.Block curPtr dqSlice raw ∗
               RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest) ∗
          m.Heap pa sa }
  have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr prevSessionStatesNextAtom.id) callSpec := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      prevSessionStatesNextAtom protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
      callSpec (prevNextSubStack m) hcode hven protoRecPrevIterNext_decompiled ?_
      (hstack := rfl)
      (hnoGot := p063_noGot) (hentry0 := p063_entry0)
      (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [prevNextSubStack, protoRecPrevIterNextHints]; omega))
      (hchkShape := p063_chkShape)
      (hstrong := by decide +kernel)
    v2_start as [#hctx [hpre hab0Mem]]
    have hab0 : (allocaBase 0).toNat + 688 ≤ 2 ^ 64 := by
      have h := (hab 0 688 rfl).2; have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := (by decide); omega
    dsimp only [callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
    iDestruct hpre as [%hpre [hout [hit0 [hit1 [hslice hheap]]]]]
    obtain ⟨hx0, hx1, hout344, hiter16, hsl63, hslBnd, hbnd_sl, hpa_in, hsa_in⟩ := hpre
    subst a0 a1
    cases slice with
    | nil =>
      dsimp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        prevNextPhys, prevNextSlots, Nat.sub_zero, PrevIterNextOutOwn, ptsToU64]
      iDestruct (Entails.of_eq (ptsToUninit_add (addr := outPtr) (m := 8) (n := 336) (by decide)))
        with [hout] as [hout8 hout336]
      wp_steps
      wp_branch heq; swap; · exfalso; simp at heq
      wp_steps; wp_ret
      iExists physAvail, slotsAvail
      iSplit; · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      dsimp only [ptsToU64, prevIterNoneWord]; iFrame
    | cons raw rest =>
      dsimp only [PrevNextBounded, prevNextPhys, prevNextSlots] at hbnd_sl hpa_in hsa_in ⊢
      dsimp only [RustVecU8SliceOwn]
      iDestruct hslice as [hhead hrest]
      iDestruct (show RustVecU8Own m.Block curPtr dqSlice raw ⊢
          ∃ₛ eCap : Nat, ∃ₛ rawBuf : BitVec 64,
            ⌜curPtr.toNat + 24 ≤ 2 ^ 64 ∧ raw.length ≤ eCap ∧ eCap < 2 ^ 63 ∧
              rawBuf ≠ 0#64 ∧ rawBuf.toNat + eCap ≤ 2 ^ 64⌝ ∗
            ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
            ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
            ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
            ptsTo rawBuf dqSlice raw ∗
            (if eCap = 0 then emp
             else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) by
        dsimp only [RustVecU8Own, ptsToU64]
        iStart as ⟨%eCap, %rawBuf, %hp, h0, h1, h2, hrest0⟩
        iExists eCap, rawBuf; iSplit; · exact hp
        iDestruct (Entails.of_eq (extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hp.2.1)) with [hrest0] as [hraw hbufRest]
        rw [show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]; iFrame)
        with [hhead] as ⟨%eCap, %rawBuf, %hePure, heCap, heBuf, heLen, hraw, hbufRest⟩
      obtain ⟨hhdr, hle, hc63, hne, hbnd⟩ := hePure
      have hneq_end : (curPtr == curPtr + BitVec.ofNat 64 (24 * (rest.length + 1))) = false := by
        have hsl63' : 24 * (rest.length + 1) < 2 ^ 63 := by simpa [List.length_cons] using hsl63
        apply beq_false_of_ne; intro heq
        have h0 : BitVec.ofNat 64 (24 * (rest.length + 1)) = 0#64 := by
          have h1 : curPtr + 0#64 = curPtr + BitVec.ofNat 64 (24 * (rest.length + 1)) := by simpa [BitVec.add_zero] using heq
          generalize BitVec.ofNat 64 (24 * (rest.length + 1)) = d at h1 ⊢; clear *- h1; bv_omega
        have hto := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; simp at hto
      dsimp only [ptsToU64]
      wp_steps
      wp_branch heq; · exfalso; simp only [List.length_cons] at heq; rw [AtomSep.conditionHolds_EQ_subPState, hneq_end] at heq; cases heq
      let c : P063Ctx (ctx := ctx) m :=
        { codecs, hpl, halloc, hro169, hrt, hm, allocaBase,
          post := fun rv => callSpec.post [AbiVal.gpr outPtr, AbiVal.gpr iterPtr] (VDec.V2.abiValsOfVals rv) ∗ (ptsToUninit (allocaBase 0) 688 ∗ emp),
          tailPost := fun rv => callSpec.post [AbiVal.gpr outPtr, AbiVal.gpr iterPtr] (VDec.V2.abiValsOfVals rv),
          outPtr, hout344, hab0, h169_nz }
      iApply (p063_cons_b1 c hro4e0 iterPtr curPtr rawBuf dqSlice raw rest eCap physAvail slotsAvail
        hhdr hle hc63 hne hbnd hbnd_sl hpa_in hsa_in (fun rv pa sa hpa hsa => by
          dsimp only [c, callSpec, prevNextPhys, prevNextSlots]
          iStart as [ho [hr [hh [hab [hi0 [hi1 [hc0 [hc1 [hc2 [hbr hrest']]]]]]]]]]
          iSplitR [hab]; swap; · iSplitR []; swap; · iPureIntro
                                 iExact hab
          iExists pa, sa; iSplit; · exact ⟨hpa, hsa⟩
          iSplitR [hh]; swap; · iExact hh
          iSplitL [ho]; · iExact ho
          iSplitL [hi0]; · dsimp only [ptsToU64]; iExact hi0
          iSplitL [hi1]; · dsimp only [ptsToU64]; iExact hi1
          iSplitR [hrest']; swap; · iExact hrest'
          dsimp only [RustVecU8Own, ptsToU64]; iExists eCap, rawBuf
          iSplit; · exact ⟨hhdr, hle, hc63, hne, hbnd⟩
          rw [extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle,
              show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]; iFrame))
      rw [show curPtr + BitVec.ofNat 64 (8 + 8) = (curPtr + 8#64) + 8#64 by bv_omega]
      iFrame
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) ?_ ?_ hfn
  · intro rb; dsimp only [callSpec, previousSessionStatesNextSpec, CallSig.readArgs, g2, RegLoc.read,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; exact Entails.rfl
  · intro rb rb' _hcs; dsimp only [callSpec, previousSessionStatesNextSpec]
    cases slice <;> dsimp only [RustVecU8SliceOwn] <;> simp only [sepConj_assoc] <;> exact Entails.rfl

end

end LibsignalBinary.Proofs.Protocol.SessionRecord4
