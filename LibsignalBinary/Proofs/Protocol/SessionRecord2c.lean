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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoRecArchiveInnerDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2b

/-!
# `SessionRecord::archive_current_state_inner` VDec V2 Contract (`P065`, `Protocol.SessionRecord2c`)

Proves `SessionTail320Own` relocation and the top-level `0-sorry` ProofLib V2 contract
`archive_current_state_inner_atom_ok` (`P065`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded affine_elim
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_ofAbiSpec abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Defs (
  rawVecGrowOne24Cap rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoPendingKyberData
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen sessionStructureEncodedLenSpec session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  max_malloc_req_lt_pow63
  RelocAt reloc_ptsTo reloc_pair reloc_congr
  reloc_vecU8 reloc_vecChain reloc_optChain reloc_optPendingPreKey reloc_optPendingKyber
  pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff ofNat64_sub_one cmn3_hi_false leBytes128_pair64
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  archiveCurrentStateInnerAtom clearPending promotePrev ProtocolSessionRecordCodecs
  sessionStructureEncodeRawSpec sessionStructureEncodeRawZeroSpec
  encodeSessionStructure_length encode_raw_zero_atom_ok
  rustVecU8SliceOwn_split_at writeSlice_prepend_24
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed archiveCurrentStateInnerSpec
  grow24_le39_bounds mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (
  vecU8Slice_to_raw vecU8Slice_of_raw rawVecGrowOne24Cap_gt
)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.ProtoRecArchiveInnerDecomp (
  protoRecArchiveInnerHints protoRecArchiveInnerIR protoRecArchiveInnerMachCFG
  protoRecArchiveInner_decompiled
)

/-! ## 1. `320`-Byte `SessionStructure` Tail Relocation -/

@[expose] public def SessionTail320Own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block p dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (p + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (p + 0x48#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (p + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (p + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (p + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (p + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x130#64) dq sd.sessionVersion ∗
  ptsToU32 (p + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (p + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x13c#64) dq sd.localRegistrationId

public theorem reloc_sessionTail320 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) :
    RelocAt (fun p => SessionTail320Own block p dq sd) dq 320 := by
  dsimp only [SessionTail320Own]
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have h1 := reloc_pair (reloc_vecU8 block dq sd.remoteIdentityPublic) (reloc_vecU8 block dq sd.rootKey)
  have h2 := reloc_pair (reloc_pair h1 (reloc_vecChain block dq sd.receiverChains))
    (reloc_vecU8 block dq sd.aliceBaseKey)
  have h3 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h2 (reloc_vecU8 block dq sd.pqRatchetState))
    (reloc_optChain block dq sd.senderChain)) (reloc_optPendingPreKey block dq sd.pendingPreKey))
    (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  have h4 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h3
    (reloc_ptsTo dq (leBytes32 sd.sessionVersion)))
    (reloc_ptsTo dq (leBytes32 sd.previousCounter)))
    (reloc_ptsTo dq (leBytes32 sd.remoteRegistrationId)))
    (reloc_ptsTo dq (leBytes32 sd.localRegistrationId))
  refine reloc_congr (fun p => ?_) h4
  simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl

public theorem sessionStructure_eq_head_tail320 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureOwn block p dq sd =
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own block p dq sd.localIdentityPublic ∗
        SessionTail320Own block (p + 0x18#64) dq sd) := by
  dsimp only [SessionStructureOwn, SessionTail320Own]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. ProofLib V2 Helpers, Pending-Field Openers, & Factored Stage Context -/

private abbrev g0 : List RegLoc := []
private abbrev g1 : List RegLoc := [.x 0]
private abbrev g2 : List RegLoc := [.x 0, .x 1]
private abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]

private def p065SubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max 320
    (Nat.max (128 + m.freeStackNeed) (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))

private abbrev p065Cfg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CallCfg :=
  CallCfg.ofFn pl protoRecArchiveInnerMachCFG protoRecArchiveInnerHints (p065SubStack m) .sysv

private abbrev p065StaticCfg : CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs protoRecArchiveInnerMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := protoRecArchiveInnerMachCFG.sretSyms
    retCount := protoRecArchiveInnerHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf protoRecArchiveInnerMachCFG.symSimdSigs
    vretCount := protoRecArchiveInnerHints.retVRegs.length }

private abbrev p065Target (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match protoRecArchiveInnerMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

private theorem checkCall_p065 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : p065StaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ p065SubStack m) :
    VDec.V2.arm64V2Arch.checkCall (p065Cfg m) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, p065Cfg, p065StaticCfg, CallCfg.ofFn, CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

private theorem ipm_grab {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q :=
  AtomSep.sepImp_mp_symm P Q

set_option hygiene false in
local macro "v2_call_c" sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ p065SubStack m := ?_
  swap
  $hst
  have hchk_tmp := checkCall_p065 m (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ AtomSep.ABI.V2.FnSpecAt onExit (p065Target pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [p065Target, protoRecArchiveInnerMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

private theorem open_rustVecU8_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap := by
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem forget_vec_buf (p : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hbnd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit p cap := by
  iStart as [hbs hrem]; iMod (ptsTo_uninit_of_full p bs) with [hbs] as hbsU; iModIntro
  rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (addr := p) (m := bs.length) (n := cap - bs.length) (by omega)]; iFrame!

private theorem forget_hdr24 (p a b c : BitVec 64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b) ∗ ptsTo (p + 16#64) .full (leBytes64 c)) ⊢
      |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]
  iMod (forget_ptsTo (n := 8) (AtomSep.Pure.leBytes64_length a)) with [h0] as u0
  iMod (forget_ptsTo (n := 8) (AtomSep.Pure.leBytes64_length b)) with [h1] as u1
  iMod (forget_ptsTo (n := 8) (AtomSep.Pure.leBytes64_length c)) with [h2] as u2
  iModIntro
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; iFrame!

private theorem ptsTo_join_at (p q : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hq : q = p + BitVec.ofNat 64 bs1.length) (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo q .full bs2) ⊢ ptsTo p .full (bs1 ++ bs2) := by
  subst hq; exact Entails.of_eq (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hb).symm

private theorem ofNat64_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl, ofNat64_toNat hn, Nat.mod_eq_of_lt hn]

private theorem ofNat64_bit63_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have hd : n / 2 ^ 63 = 0 := Nat.div_eq_of_lt hn
  rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]; decide

private def p065RetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab0 recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : List VDec.IR.Val → SepProp :=
  fun rv =>
    (∃ₛ pa sa : Nat,
      ⌜(CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) = (if curr.isSome then 1#64 else 0#64) ∧
        physAvail - archiveCurrPhys curr ≤ pa ∧ slotsAvail - archiveCurrSlots curr ≤ sa⌝ ∗
      SessionRecordRawOwn m.Block recPtr .full (promotePrev prev curr) none ∗
      m.Heap pa sa) ∗
    (ptsToUninit ab0 392 ∗ emp)

private def P065EncState (block : BitVec 64 → Nat → SepProp)
    (ab0 recPtr : BitVec 64) (tail336 : List (BitVec 8)) (sd : ProtoSessionData)
    (encCap : Nat) (encBuf : BitVec 64) : SepProp :=
  let encBs := encodeSessionStructure (clearPending sd)
  ptsTo (recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (recPtr + 32#64) .full tail336 ∗
  SessionStructureOwn block ab0 .full (clearPending sd) ∗
  ptsTo (ab0 + 344#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
  ptsTo (ab0 + 360#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
  ptsToUninit (ab0 + 368#64) 24 ∗
  (if encCap = 0 then emp
   else ptsTo encBuf .full encBs ∗
     ptsToUninit (encBuf + BitVec.ofNat 64 encBs.length) (encCap - encBs.length) ∗
     block encBuf encCap)

/-- Bundled invariant context across `P065` stages (`B4`..`B19`). -/
private structure P065Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hsess : ctx ⊢ ProtocolSessionCoreCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  allocaBase : VDec.IR.AllocaId → BitVec 64
  tailPost : List VDec.IR.Val → SepProp
  recPtr : BitVec 64
  prev : List (List (BitVec 8))
  sd : ProtoSessionData
  tail336 : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  cap : Nat
  hrec_nz : recPtr ≠ 0#64
  hrec_al : recPtr.toNat % 8 = 0
  hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64
  hrec24 : recPtr.toNat + 24 ≤ 2 ^ 64
  hab0_bnd : (allocaBase 0).toNat + 392 ≤ 2 ^ 64
  htail336 : tail336.length = 336
  hli63 : cap < 2 ^ 63
  hbnd_curr : ArchiveCurrBounded (some sd)
  hpa_in : archiveCurrPhys (some sd) ≤ physAvail
  hsa_in : archiveCurrSlots (some sd) ≤ slotsAvail

private abbrev P065Ctx.prev1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (c : P065Ctx (ctx := ctx) m) :
    List (List (BitVec 8)) :=
  if 40 ≤ c.prev.length then c.prev.dropLast else c.prev

/-- Uniformly opens `OptPendingPreKeyOwn` into skip (`slt 1 = true` + `tail40`) or free (`bCap > 0` + `bBuf` + `tail32` + uninit). -/
private theorem open_ppk_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block p .full opt ⊢ |==>
      ∃ₛ capWord : BitVec 64, ∃ₛ optBuf : Option (BitVec 64 × Nat),
        ptsTo p .full (leBytes64 capWord) ∗
        match optBuf with
        | none =>
          ∃ₛ t40 : List (BitVec 8), ⌜capWord.slt 1#64 = true ∧ t40.length = 40⌝ ∗
            ptsTo (p + 8#64) .full t40
        | some (bBuf, bCap) =>
          ∃ₛ t32 : List (BitVec 8),
            ⌜capWord = BitVec.ofNat 64 bCap ∧ bCap ≠ 0 ∧ bCap < 2 ^ 63 ∧ bBuf ≠ 0#64 ∧
              capWord.slt 1#64 = false ∧ t32.length = 32⌝ ∗
            ptsTo (p + 8#64) .full (leBytes64 bBuf) ∗
            ptsTo (p + 16#64) .full t32 ∗
            ptsToUninit bBuf bCap ∗ block bBuf bCap := by
  cases opt with
  | none =>
    dsimp only [OptPendingPreKeyOwn, ptsToU64]
    iStart as ⟨%t40, %hp, htag, ht40⟩
    iModIntro; iExists vecNoneNicheWord, none; dsimp only
    iSplitL [htag]; · iExact htag
    iExists t40; iSplit; · exact ⟨by decide, hp.2⟩
    iExact ht40
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn, RustVecU8Own, ptsToU64, ptsToU32]
    simp only [↓reduceIte]
    iStart as ⟨%padEnd, %hpEnd, hvec, hoptId, hts, hspk, hpadMem⟩
    iDestruct hvec as ⟨%bCap, %bBuf, %hbPure, hcap, hbuf, hlen, hbRest⟩
    obtain ⟨_, hbLe, hb63, hbNe, hbBnd⟩ := hbPure
    iDestruct (ptsTo_join_at (p + 40#64) (p + 44#64) (leBytes32 ppk.signedPreKeyId) padEnd
      (by simp) (by simp [hpEnd.2])) with [hspk hpadMem] as h8End
    iDestruct (ptsTo_join_at (p + 32#64) (p + 40#64) (leBytes64 ppk.timestamp) (leBytes32 ppk.signedPreKeyId ++ padEnd)
      (by simp) (by simp [hpEnd.2])) with [hts h8End] as h16
    have hid8 : (match ppk.preKeyId with
        | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
            ptsTo (p + 24#64) .full (leBytes32 0#32) ∗ ptsTo (p + 28#64) .full padId
        | some id => ptsTo (p + 24#64) .full (leBytes32 1#32) ∗ ptsTo (p + 28#64) .full (leBytes32 id)) ⊢
        ∃ₛ b8 : List (BitVec 8), ⌜b8.length = 8⌝ ∗ ptsTo (p + 24#64) .full b8 := by
      cases ppk.preKeyId with
      | none =>
        dsimp only; iStart as ⟨%padId, %hpadId, h0, h1⟩
        iDestruct (ptsTo_join_at (p + 24#64) (p + 28#64) (leBytes32 0#32) padId
          (by simp) (by simp [hpadId])) with [h0 h1] as h8
        iExists (leBytes32 0#32 ++ padId); iSplit; · simp [hpadId]
        iExact h8
      | some id =>
        dsimp only; iStart as [h0 h1]
        iDestruct (ptsTo_join_at (p + 24#64) (p + 28#64) (leBytes32 1#32) (leBytes32 id)
          (by simp) (by simp)) with [h0 h1] as h8
        iExists (leBytes32 1#32 ++ leBytes32 id); iSplit; · simp
        iExact h8
    iDestruct (hid8) with [hoptId] as ⟨%b8, %hb8, hb8Mem⟩
    iDestruct (ptsTo_join_at (p + 24#64) (p + 32#64) b8 (leBytes64 ppk.timestamp ++ (leBytes32 ppk.signedPreKeyId ++ padEnd))
      (by rw [hb8]; bv_omega) (by simp [hb8, hpEnd.2])) with [hb8Mem h16] as h24
    iDestruct (ptsTo_join_at (p + 16#64) (p + 24#64) (leBytes64 (BitVec.ofNat 64 ppk.baseKey.length))
      (b8 ++ (leBytes64 ppk.timestamp ++ (leBytes32 ppk.signedPreKeyId ++ padEnd)))
      (by simp) (by simp [hb8, hpEnd.2])) with [hlen h24] as h32
    set t32 := leBytes64 (BitVec.ofNat 64 ppk.baseKey.length) ++ (b8 ++ (leBytes64 ppk.timestamp ++ (leBytes32 ppk.signedPreKeyId ++ padEnd)))
    have ht32 : t32.length = 32 := by simp [t32, hb8, hpEnd.2]
    by_cases h0 : bCap = 0
    · subst h0; simp only [↓reduceIte]
      iDestruct (ptsTo_join_at (p + 8#64) (p + 16#64) (leBytes64 bBuf) t32
        (by simp) (by simp [ht32])) with [hbuf h32] as h40
      iModIntro; iExists (BitVec.ofNat 64 0), none; dsimp only
      iSplitL [hcap]; · iExact hcap
      iExists (leBytes64 bBuf ++ t32); iSplit; · exact ⟨by decide, by simp [ht32]⟩
      iExact h40
    · simp only [h0, ↓reduceIte]
      iDestruct hbRest as [hbs [huninit hblk]]
      iMod (forget_vec_buf bBuf ppk.baseKey bCap hbLe hbBnd) with [hbs huninit] as hbufU
      iModIntro; iExists (BitVec.ofNat 64 bCap), (some (bBuf, bCap)); dsimp only
      iSplitL [hcap]; · iExact hcap
      iExists t32
      have hslt_f : (BitVec.ofNat 64 bCap).slt 1#64 = false := by
        cases h : (BitVec.ofNat 64 bCap).slt 1#64 with
        | false => rfl
        | true => exfalso; exact h0 ((slt_one_eq_true_iff hb63).mp h)
      iSplit; · exact ⟨rfl, h0, hb63, hbNe, hslt_f, ht32⟩
      iFrame!

/-- Uniformly opens `OptPendingKyberOwn` into skip or free. -/
private theorem open_pkb_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoPendingKyberData) :
    OptPendingKyberOwn block p .full opt ⊢ |==>
      ∃ₛ capWord : BitVec 64, ∃ₛ optBuf : Option (BitVec 64 × Nat),
        ptsTo p .full (leBytes64 capWord) ∗
        match optBuf with
        | none =>
          ∃ₛ t24 : List (BitVec 8), ⌜capWord.slt 1#64 = true ∧ t24.length = 24⌝ ∗
            ptsTo (p + 8#64) .full t24
        | some (kBuf, kCap) =>
          ∃ₛ t16 : List (BitVec 8),
            ⌜capWord = BitVec.ofNat 64 kCap ∧ kCap ≠ 0 ∧ kCap < 2 ^ 63 ∧ kBuf ≠ 0#64 ∧
              capWord.slt 1#64 = false ∧ t16.length = 16⌝ ∗
            ptsTo (p + 8#64) .full (leBytes64 kBuf) ∗
            ptsTo (p + 16#64) .full t16 ∗
            ptsToUninit kBuf kCap ∗ block kBuf kCap := by
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn, ptsToU64]
    iStart as ⟨%t24, %hp, htag, ht24⟩
    iModIntro; iExists vecNoneNicheWord, none; dsimp only
    iSplitL [htag]; · iExact htag
    iExists t24; iSplit; · exact ⟨by decide, hp.2⟩
    iExact ht24
  | some pkb =>
    dsimp only [OptPendingKyberOwn, RustVecU8Own, ptsToU64, ptsToU32]
    simp only [↓reduceIte]
    iStart as ⟨%pad4, %hp4, hvec, hkid, hpadMem⟩
    iDestruct hvec as ⟨%kCap, %kBuf, %hkPure, hcap, hbuf, hlen, hkRest⟩
    obtain ⟨_, hkLe, hk63, hkNe, hkBnd⟩ := hkPure
    iDestruct (ptsTo_join_at (p + 24#64) (p + 28#64) (leBytes32 pkb.preKeyId) pad4
      (by simp) (by simp [hp4.2])) with [hkid hpadMem] as h8
    iDestruct (ptsTo_join_at (p + 16#64) (p + 24#64) (leBytes64 (BitVec.ofNat 64 pkb.ciphertext.length))
      (leBytes32 pkb.preKeyId ++ pad4) (by simp) (by simp [hp4.2])) with [hlen h8] as h16
    set t16 := leBytes64 (BitVec.ofNat 64 pkb.ciphertext.length) ++ (leBytes32 pkb.preKeyId ++ pad4)
    have ht16 : t16.length = 16 := by simp [t16, hp4.2]
    by_cases h0 : kCap = 0
    · subst h0; simp only [↓reduceIte]
      iDestruct (ptsTo_join_at (p + 8#64) (p + 16#64) (leBytes64 kBuf) t16
        (by simp) (by simp [ht16])) with [hbuf h16] as h24
      iModIntro; iExists (BitVec.ofNat 64 0), none; dsimp only
      iSplitL [hcap]; · iExact hcap
      iExists (leBytes64 kBuf ++ t16); iSplit; · exact ⟨by decide, by simp [ht16]⟩
      iExact h24
    · simp only [h0, ↓reduceIte]
      iDestruct hkRest as [hbs [huninit hblk]]
      iMod (forget_vec_buf kBuf pkb.ciphertext kCap hkLe hkBnd) with [hbs huninit] as hbufU
      iModIntro; iExists (BitVec.ofNat 64 kCap), (some (kBuf, kCap)); dsimp only
      iSplitL [hcap]; · iExact hcap
      iExists t16
      have hslt_f : (BitVec.ofNat 64 kCap).slt 1#64 = false := by
        cases h : (BitVec.ofNat 64 kCap).slt 1#64 with
        | false => rfl
        | true => exfalso; exact h0 ((slt_one_eq_true_iff hk63).mp h)
      iSplit; · exact ⟨rfl, h0, hk63, hkNe, hslt_f, ht16⟩
      iFrame!

/-! ## 3. Factored VDec V2 Stage Proofs (`B18` ← `B16` ← `B14` ← `B4`) -/

private abbrev P065Ctx.wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (c : P065Ctx (ctx := ctx) m)
    (blk : Nat) (args : List VDec.IR.Val) : SepProp :=
  wpBlock onExit (p065Cfg m) protoRecArchiveInnerIR c.allocaBase
    (p065RetPost m (c.allocaBase 0) c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail)
    blk args c.tailPost

section P065Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P065Ctx (ctx := ctx) m)

private theorem p065_blk18 (newBuf encBuf : BitVec 64) (newCap pa2 sa2 encCap : Nat)
    (hprev1_lt : c.prev1.length < newCap) (hnew63 : newCap < 2 ^ 63) (hnew24_63 : 24 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hpa2 : c.physAvail - archiveCurrPhys (some c.sd) ≤ pa2)
    (hsa2 : c.slotsAvail - archiveCurrSlots (some c.sd) ≤ sa2)
    (hencLe : (encodeSessionStructure (clearPending c.sd)).length ≤ encCap)
    (hencCap63 : encCap < 2 ^ 63) (hencNe : encBuf ≠ 0#64) (hencBnd : encBuf.toNat + encCap ≤ 2 ^ 64) :
    (□ ctx ∗ (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
      ptsToUninit newBuf 24 ∗
      RustVecU8SliceOwn m.Block (newBuf + 24#64) .full c.prev1 ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1))) (24 * (newCap - (c.prev1.length + 1))) ∗
      m.Block newBuf (24 * newCap) ∗
      P065EncState m.Block (c.allocaBase 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa2 sa2)) ⊢
    c.wp 18 [.i64 (BitVec.ofNat 64 c.prev1.length), .i64 newBuf, .i64 c.recPtr, .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  set encBs := encodeSessionStructure (clearPending c.sd)
  iStart as [#hctx [hcap [hbuf [hlen [hnb24 [hslice [huninit [hblk [henc hheap]]]]]]]]]
  dsimp only [P065EncState]
  iDestruct henc as [hrecTag [hrecTail [hsd [hab344 [hab360 [hab368 hencRest]]]]]]
  iDestruct (show ptsToUninit newBuf 24 ⊢ ptsToUninit newBuf 16 ∗ ptsToUninit (newBuf + 16#64) 8 from
    Entails.of_eq (ptsToUninit_add (addr := newBuf) (m := 16) (n := 8) (by decide))) with [hnb24] as [hnb16 hnb8]
  wp_steps
  rw [show BitVec.ofNat 64 (392 + 18446744073709551584) = 360#64 from rfl]
  wp_steps
  v2_call_c 6 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.allocaBase 0) (clearPending c.sd) pa2 sa2 m.freeStackNeed)
    (drop_glue_session_structure_atom_ok m (c.allocaBase 0) (clearPending c.sd) pa2 sa2 c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [p065SubStack, dropGlueSessionStructureSpec]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  dsimp only [dropGlueSessionStructureSpec, AtomSep.ABI.V2.writeGpr8]
  iSplitL [hsd hheap]
  · iSplit; · rfl
    iFrame
  iIntros [hab0_344 hheap]
  wp_steps; wp_jump; wp_steps
  rw [ofNat64_add_one (by omega), leBytes128_pair64]
  iDestruct (show ptsTo newBuf .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ⊢
      ptsToU64 newBuf .full (BitVec.ofNat 64 encCap) ∗ ptsToU64 (newBuf + 8#64) .full encBuf from
    Entails.of_eq (ptsToU64_pair_eq newBuf (BitVec.ofNat 64 encCap) encBuf).symm)
    with [hnb16] as [hnbCap hnbBuf]
  have hpack_enc := pack_rustVecU8Src (block := m.Block) (ptr := newBuf) (bufPtr := encBuf)
    (dq := .full) (cap := encCap) (bs := encBs) ⟨by omega, hencLe, hencCap63, hencNe, hencBnd⟩
  simp only [↓reduceIte] at hpack_enc
  iDestruct (hpack_enc) with [hnbCap hnbBuf hnb8 hencRest] as hencVec
  iMod (forget_ptsTo (n := 16) (by simp : (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf).length = 16))
    with [hab344] as hu344
  iMod (forget_ptsTo (n := 8) (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 encBs.length)))
    with [hab360] as hu360
  wp_ret
  dsimp only [p065RetPost, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal]
  have hret1 : BitVec.zeroExtend 64
      (if Arm64.ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 c.cap) 1#64) then 0#32 else 0#32 + 1#32) = 1#64 := by
    have hne : BitVec.ofNat 64 c.cap + 1#64 ≠ 0#64 := by simpa using ofNat64_add_one_ne_zero c.hli63
    simp [Arm64.ConditionHolds, hne]
  have hnz_nc : newCap ≠ 0 := by omega
  iSplitL [hcap hbuf hlen hencVec hslice huninit hblk hrecTag hrecTail hheap]
  · iExists pa2, sa2; iSplit; · exact ⟨hret1, hpa2, hsa2⟩
    iSplitR [hheap]; swap; · iExact hheap
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, promotePrev]
    iSplit; · exact c.hrec368
    iSplitR [hrecTag hrecTail]
    · dsimp only [RustVecVecU8Own, ptsToU64]; iExists newCap, newBuf
      simp only [hnz_nc, ↓reduceIte, List.length_cons, RustVecU8SliceOwn]
      iSplit; · exact ⟨c.hrec24, by dsimp only [P065Ctx.prev1] at hprev1_lt; omega, hnew63, hnew24_63, hnewNe, hnewAl, hnewBnd⟩
      dsimp only [P065Ctx.prev1, encBs]; iFrame
    · iExists c.tail336; iSplit; · exact ⟨by have := c.hrec368; bv_omega, c.htail336⟩
      dsimp only [ptsToU64]
      rw [show (c.recPtr + 0x18#64) + 8#64 = c.recPtr + 32#64 by bv_omega]; iFrame
  · iSplitR []; swap; · iPureIntro
    rw [show (392 : Nat) = 368 + 24 from rfl, ptsToUninit_add (by decide),
        show (368 : Nat) = 360 + 8 from rfl, ptsToUninit_add (by decide),
        show (360 : Nat) = 344 + 16 from rfl, ptsToUninit_add (by decide)]
    iFrame

private theorem p065_blk16 (newBuf encBuf : BitVec 64) (newCap pa2 sa2 encCap : Nat)
    (hprev1_lt : c.prev1.length < newCap) (hnew63 : newCap < 2 ^ 63) (hnew24_63 : 24 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hpa2 : c.physAvail - archiveCurrPhys (some c.sd) ≤ pa2)
    (hsa2 : c.slotsAvail - archiveCurrSlots (some c.sd) ≤ sa2)
    (hencLe : (encodeSessionStructure (clearPending c.sd)).length ≤ encCap)
    (hencCap63 : encCap < 2 ^ 63) (hencNe : encBuf ≠ 0#64) (hencBnd : encBuf.toNat + encCap ≤ 2 ^ 64) :
    (□ ctx ∗ (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
      RustVecU8SliceOwn m.Block newBuf .full c.prev1 ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (newCap - c.prev1.length)) ∗
      m.Block newBuf (24 * newCap) ∗
      P065EncState m.Block (c.allocaBase 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa2 sa2)) ⊢
    c.wp 16 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  iStart as [#hctx [hcap [hbuf [hlen [hslice [huninit [hblk [henc hheap]]]]]]]]
  wp_steps
  wp_branch hzero
  · have hp1_0 : c.prev1.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hzero
    have hp1_nil : c.prev1 = [] := List.eq_nil_of_length_eq_zero hp1_0
    have hsp_u : ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (newCap - c.prev1.length)) =
        (ptsToUninit newBuf 24 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1))) (24 * (newCap - (c.prev1.length + 1)))) := by
      rw [hp1_0, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero,
          show 24 * newCap = 24 + 24 * (newCap - 1) by omega, ptsToUninit_add (by omega)]
    iDestruct (Entails.of_eq hsp_u) with [huninit] as [hnb24 huninit']
    have hslice_nil : RustVecU8SliceOwn m.Block newBuf .full c.prev1 =
        RustVecU8SliceOwn m.Block (newBuf + 24#64) .full c.prev1 := by simp [hp1_nil, RustVecU8SliceOwn]
    rw [hslice_nil]
    iApply (p065_blk18 c newBuf encBuf newCap pa2 sa2 encCap hprev1_lt hnew63 hnew24_63
      hnewNe hnewAl hnewBnd hpa2 hsa2 hencLe hencCap63 hencNe hencBnd)
    iFrame
  · have hp1_pos : 0 < c.prev1.length := by
      by_contra h0; have hz : c.prev1.length = 0 := by omega
      rw [hz] at hzero; exact absurd hzero (by decide)
    iDestruct (vecU8Slice_to_raw m.Block .full c.prev1 newBuf (by omega))
      with [hslice] as ⟨%raw, %hrawLen, [hraw hpayloads]⟩
    have hsp_u : ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (newCap - c.prev1.length)) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) 24 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1))) (24 * (newCap - (c.prev1.length + 1)))) := by
      rw [show 24 * (newCap - c.prev1.length) = 24 + 24 * (newCap - (c.prev1.length + 1)) by omega,
          ptsToUninit_add (by omega),
          show (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) + 24#64 =
            newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1)) by bv_omega]
    iDestruct (Entails.of_eq hsp_u) with [huninit] as [hu24_uninit huninit']
    iMaterialize hu24_uninit as ⟨%u24, %hu24, hu24Mem⟩
    iDestruct (ptsTo_join_at newBuf (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) raw u24
      (by rw [hrawLen]) (by rw [hrawLen, hu24]; omega)) with [hraw hu24Mem] as hbufAll
    have hlen_shl : ((BitVec.ofNat 64 c.prev1.length + (BitVec.ofNat 64 c.prev1.length <<< 1)) <<< 3).toNat =
        24 * c.prev1.length := mul24_shl_eq (by omega)
    wp_steps
    v2_call_c 5 g3 g1 (memmoveInBufSpec newBuf (raw ++ u24) 24 0) (c.hmemmove newBuf (raw ++ u24) 24 0) stack (exact Nat.zero_le _)
    dsimp only [memmoveInBufSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hbufAll]
    · iSplit
      · rw [hlen_shl, List.length_append, hrawLen, hu24]
        exact ⟨rfl, (BitVec.add_zero _).symm, by omega, by omega, by omega, by omega⟩
      iExact hbufAll
    iIntros %_mmRet [hbufMoved %_hmm]
    rw [hlen_shl, ← hrawLen]
    obtain ⟨hws, htake24⟩ := writeSlice_prepend_24 (raw := raw) (u24 := u24) (by omega) hu24
    rw [hws]
    iDestruct (show ptsTo newBuf .full (raw.take 24 ++ raw) ⊢
        ptsTo newBuf .full (raw.take 24) ∗ ptsTo (newBuf + 24#64) .full raw by
      have h := ptsTo_append (addr := newBuf) (dq := .full) (bs1 := raw.take 24) (bs2 := raw)
        (by rw [htake24, hrawLen]; omega)
      rw [htake24] at h; exact Entails.of_eq h) with [hbufMoved] as [hpre24 hrawShifted]
    iMod (forget_ptsTo htake24) with [hpre24] as hnb24
    iDestruct (vecU8Slice_of_raw m.Block .full c.prev1 (newBuf + 24#64) raw (by bv_omega))
      with [hrawShifted hpayloads] as hslice'
    wp_steps; wp_jump
    iApply (p065_blk18 c newBuf encBuf newCap pa2 sa2 encCap hprev1_lt hnew63 hnew24_63
      hnewNe hnewAl hnewBnd hpa2 hsa2 hencLe hencCap63 hencNe hencBnd)
    iFrame

private abbrev P065PrevVec (pBuf : BitVec 64) (pCap : Nat) : SepProp :=
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
  ptsTo (c.recPtr + 8#64) .full (leBytes64 pBuf) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
  (if pCap = 0 then emp
   else RustVecU8SliceOwn m.Block pBuf .full c.prev1 ∗
     ptsToUninit (pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (pCap - c.prev1.length)) ∗
     m.Block pBuf (24 * pCap))

private theorem p065_blk14 (pBuf encBuf : BitVec 64) (pCap pa1 sa1 encCap : Nat)
    (hp63 : pCap < 2 ^ 63) (hp24_63 : 24 * pCap < 2 ^ 63)
    (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hpa1 : c.physAvail - mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd))) ≤ pa1)
    (hsa1 : c.slotsAvail - mallocSlotsCost (Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd))) ≤ sa1)
    (hencCap_eq : encCap = (encodeSessionStructure (clearPending c.sd)).length)
    (henc63 : (encodeSessionStructure (clearPending c.sd)).length < 2 ^ 63)
    (hencNe : encBuf ≠ 0#64) (hencBnd : encBuf.toNat + encCap ≤ 2 ^ 64)
    (hp1Le : c.prev1.length ≤ pCap) (hp1Lt : 40 ≤ c.prev.length → c.prev1.length < pCap)
    (hp1Eq : c.prev.length ≤ 39 → c.prev1.length = c.prev.length) :
    (□ ctx ∗ (P065PrevVec c pBuf pCap ∗
      ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.recPtr + 32#64) .full c.tail336 ∗
      SessionStructureOwn m.Block (c.allocaBase 0) .full (clearPending c.sd) ∗
      ptsToUninit (c.allocaBase 0 + 344#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 24 ∗
      (if encCap = 0 then emp else ptsToUninit encBuf encCap ∗ m.Block encBuf encCap) ∗
      m.Heap pa1 sa1)) ⊢
    c.wp 14 [.i64 (BitVec.ofNat 64 encCap), .i64 encBuf, .i64 c.recPtr,
          .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  set encBs := encodeSessionStructure (clearPending c.sd)
  have hencLen_eq : encBs.length = sessionStructureEncodedLen (clearPending c.sd) :=
    encodeSessionStructure_length (clearPending c.sd)
  have hdo_grow : pCap = c.prev1.length →
      (□ ctx ∗ (P065PrevVec c pBuf pCap ∗
        P065EncState m.Block (c.allocaBase 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa1 sa1)) ⊢
      c.wp 15 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
    dsimp only [P065Ctx.wp, P065PrevVec]
    intro hcap_eq
    have hp_le39 : c.prev.length ≤ 39 := by by_contra hgt; exact Nat.ne_of_gt (hp1Lt (by omega)) hcap_eq
    have hpCap_le39 : pCap ≤ 39 := by rw [hcap_eq, hp1Eq hp_le39]; exact hp_le39
    have hpa1_ge : Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤ pa1 := by
      have := c.hpa_in; dsimp only [archiveCurrPhys] at this; omega
    have hsa1_ge : Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤ sa1 := by
      have := c.hsa_in; dsimp only [archiveCurrSlots] at this; omega
    iStart as [#hctx [[hcap [hbuf [hlen hpRest]]] [henc hheap]]]
    wp_steps
    by_cases hpc0 : pCap = 0
    · simp only [hpc0, ↓reduceIte]
      have hp1_0 : c.prev1.length = 0 := by omega
      have hp1_nil : c.prev1 = [] := List.eq_nil_of_length_eq_zero hp1_0
      v2_call_c 3 g1 g0 (rawVecGrowOne24FreshSpec m.Heap m.Block c.recPtr pBuf pa1 sa1 m.mallocStackNeed)
        (grow_one_vec_u8_fresh_in_runtime_ctx m c.recPtr pBuf pa1 sa1 c.hpl.runtime c.hrt c.hm)
        stack (dsimp only [p065SubStack, rawVecGrowOne24FreshSpec]
               exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) 112)
                 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      dsimp only [rawVecGrowOne24FreshSpec, ptsToU64, AtomSep.ABI.V2.writeGpr8]
      iSplitL [hcap hbuf hheap]
      · iSplit; · exact ⟨rfl, c.hrec_nz, c.hrec_al, by have := c.hrec24; omega,
          Nat.le_trans (Nat.le_max_left _ _) hpa1_ge, Nat.le_trans (Nat.le_max_left _ _) hsa1_ge⟩
        iFrame
      iIntros ⟨%newBuf, %hnewPure, hcap', hbuf', hnewU96, hnewBlk, hheap'⟩
      obtain ⟨hnewNe, hnewAl, _, hnewBnd⟩ := hnewPure
      wp_steps; wp_jump
      have hnil_sl : RustVecU8SliceOwn m.Block newBuf .full c.prev1 = emp := by simp [hp1_nil, RustVecU8SliceOwn]
      have h96_eq : ptsToUninit newBuf 96 =
          ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (4 - c.prev1.length)) := by simp [hp1_0]
      rw [h96_eq]
      iApply (p065_blk16 c newBuf encBuf 4 (pa1 - mallocPhysCost 96) (sa1 - mallocSlotsCost 96) encCap
        (by omega) (by decide) (by decide) hnewNe (by omega) hnewBnd
        (by dsimp only [archiveCurrPhys]; rw [← Nat.sub_sub]
            exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_left _ _) _) (Nat.sub_le_sub_right hpa1 _))
        (by dsimp only [archiveCurrSlots]; rw [← Nat.sub_sub]
            exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_left _ _) _) (Nat.sub_le_sub_right hsa1 _))
        (by rw [hencCap_eq]) (by rw [hencCap_eq]; exact henc63) hencNe hencBnd)
      rw [hnil_sl]; iFrame
    · simp only [hpc0, ↓reduceIte]
      iDestruct hpRest as [hslice [huninit hblk]]
      iDestruct (vecU8Slice_to_raw m.Block .full c.prev1 pBuf (by omega))
        with [hslice] as ⟨%raw, %hrawLen, [hraw hpayloads]⟩
      have hu_eq : ptsToUninit (pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (pCap - c.prev1.length)) =
          ptsToUninit (pBuf + BitVec.ofNat 64 raw.length) (24 * pCap - raw.length) := by
        rw [hrawLen, hcap_eq, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
      rw [hu_eq]
      obtain ⟨hmaxR, hprR, hsrR⟩ := grow24_le39_bounds hpCap_le39
      obtain ⟨hgtR, hnc63, hnc24_63⟩ := rawVecGrowOne24Cap_gt hpCap_le39
      v2_call_c 3 g1 g0 (rawVecGrowOne24ReallocSpec m.Heap m.Block c.recPtr pBuf pCap raw pa1 sa1 (Nat.max 64 m.reallocStackNeed))
        (grow_one_vec_u8_realloc_in_runtime_ctx m c.recPtr pBuf pCap raw pa1 sa1 c.hpl.runtime c.hrt c.hm)
        stack (dsimp only [p065SubStack, rawVecGrowOne24ReallocSpec]
               exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) 112)
                 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      dsimp only [rawVecGrowOne24ReallocSpec, ptsToU64, AtomSep.ABI.V2.writeGpr8]
      iSplitL [hcap hbuf hraw huninit hblk hheap]
      · iSplit; · exact ⟨rfl, c.hrec_nz, c.hrec_al, by have := c.hrec24; omega, by omega, hpNe, by rw [hrawLen, hcap_eq], hmaxR,
          Nat.le_trans hprR (Nat.le_trans (Nat.le_max_right _ _) hpa1_ge),
          Nat.le_trans hsrR (Nat.le_trans (Nat.le_max_right _ _) hsa1_ge)⟩
        iFrame
      iIntros ⟨%newBuf, %hnewPure, hcap', hbuf', hraw', hnewUninit, hnewBlk, hheap'⟩
      obtain ⟨hnewNe, hnewAl, _, hnewBnd⟩ := hnewPure
      rw [hrawLen, show 24 * rawVecGrowOne24Cap pCap - 24 * c.prev1.length =
          24 * (rawVecGrowOne24Cap pCap - c.prev1.length) by omega]
      iDestruct (vecU8Slice_of_raw m.Block .full c.prev1 newBuf raw (by omega))
        with [hraw' hpayloads] as hslice'
      iDestruct (m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)) with [hheap'] as hheap''
      wp_steps; wp_jump
      iApply (p065_blk16 c newBuf encBuf (rawVecGrowOne24Cap pCap)
        (pa1 - reallocPhysCost (24 * rawVecGrowOne24Cap pCap))
        (sa1 - reallocSlotsCost (24 * rawVecGrowOne24Cap pCap)) encCap
        (by omega) hnc63 hnc24_63 hnewNe (by omega) hnewBnd
        (by dsimp only [archiveCurrPhys]; rw [← Nat.sub_sub]
            exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans hprR (Nat.le_max_right _ _)) _) (Nat.sub_le_sub_right hpa1 _))
        (by dsimp only [archiveCurrSlots]; rw [← Nat.sub_sub]
            exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans hsrR (Nat.le_max_right _ _)) _) (Nat.sub_le_sub_right hsa1 _))
        (by rw [hencCap_eq]) (by rw [hencCap_eq]; exact henc63) hencNe hencBnd)
      iFrame
  have hblk16_of_ne :
      Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 c.prev1.length) (BitVec.ofNat 64 pCap)) = true →
      (□ ctx ∗ (P065PrevVec c pBuf pCap ∗
        P065EncState m.Block (c.allocaBase 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa1 sa1)) ⊢
      c.wp 16 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
    dsimp only [P065Ctx.wp, P065PrevVec]
    intro hne
    have hne_nat : pCap ≠ c.prev1.length := by intro h; simp [h] at hne
    have hpCap_nz : pCap ≠ 0 := by omega
    simp only [hpCap_nz, ↓reduceIte]
    iStart as [#hctx [[hcap [hbuf [hlen [hslice [huninit hblk]]]]] [henc hheap]]]
    iApply (p065_blk16 c pBuf encBuf pCap pa1 sa1 encCap (by omega) hp63 hp24_63 hpNe hpAl hpBnd
      (by dsimp only [archiveCurrPhys]; rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le _ _) hpa1)
      (by dsimp only [archiveCurrSlots]; rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le _ _) hsa1)
      (by rw [hencCap_eq]) (by rw [hencCap_eq]; exact henc63) hencNe hencBnd)
    iFrame
  have heq_of_ne_false :
      Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 c.prev1.length) (BitVec.ofNat 64 pCap)) = false →
      pCap = c.prev1.length := by
    intro hne
    have hbv : BitVec.ofNat 64 c.prev1.length = BitVec.ofNat 64 pCap := by
      simpa [AtomSep.subPState, sub_eq_zero] using hne
    have htn := congrArg BitVec.toNat hbv
    rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at htn; exact htn.symm
  -- Execute Block 14
  dsimp only [P065PrevVec]
  iStart as [#hctx [[hcap [hbuf [hlen hpRest]]] [hrecTag [hrecTail [hsd [hab344_24 [hab368_24 [hencBufRest hheap]]]]]]]]
  iDestruct (show ptsToUninit (c.allocaBase 0 + 368#64) 24 ⊢
      ptsToUninit (c.allocaBase 0 + 368#64) 16 ∗ ptsToUninit (c.allocaBase 0 + 384#64) 8 by
    have h := ptsToUninit_add (addr := c.allocaBase 0 + 368#64) (m := 16) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h)
    with [hab368_24] as [hab368_16 hab384_8]
  iDestruct (show ptsToUninit (c.allocaBase 0 + 344#64) 24 ⊢
      ptsToUninit (c.allocaBase 0 + 344#64) 16 ∗ ptsToUninit (c.allocaBase 0 + 360#64) 8 by
    have h := ptsToUninit_add (addr := c.allocaBase 0 + 344#64) (m := 16) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h)
    with [hab344_24] as [hab344_16 hab360_8]
  wp_steps
  rw [show BitVec.ofNat 64 (392 + 18446744073709551592) = 368#64 from rfl]
  wp_steps
  rw [show BitVec.ofNat 64 (392 + 18446744073709551608) = 384#64 from rfl]
  wp_steps
  rw [show BitVec.ofNat 64 (368 + 8) = 376#64 from rfl]
  iApply (ipm_grab (P := ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encCap)) ∗
      ptsTo (c.allocaBase 0 + 376#64) .full (leBytes64 encBuf)))
  iFrame; iIntros [hab368_8 hab376_8]
  by_cases henc0 : encCap = 0
  · simp only [henc0, ↓reduceIte]
    have hencBs0 : encBs.length = 0 := by omega
    v2_call_c 7 g2 g1 (sessionStructureEncodeRawZeroSpec m.Block (c.allocaBase 0) (c.allocaBase 0 + 368#64) .full (clearPending c.sd))
      (encode_raw_zero_atom_ok m.Block (c.allocaBase 0) (c.allocaBase 0 + 368#64) .full (clearPending c.sd) c.hsess)
      stack (dsimp only [p065SubStack, sessionStructureEncodeRawZeroSpec]; exact Nat.le_trans (by decide : 80 ≤ 320) (Nat.le_max_left _ _))
    dsimp only [sessionStructureEncodeRawZeroSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hsd]
    · iSplit; · exact ⟨rfl, rfl, by omega⟩
      iExact hsd
    iIntros %_encRet hsd
    iDestruct (ptsTo_join_at (c.allocaBase 0 + 368#64) (c.allocaBase 0 + 376#64) (leBytes64 0#64) (leBytes64 encBuf)
      (by simp) (by simp)) with [hab368_8 hab376_8] as hab368_pair
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551592) = 368#64 from rfl]
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551608) = 384#64 from rfl]
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551584) = 360#64 from rfl]
    wp_steps; rw [leBytes128_pair64]
    iDestruct (Entails.of_eq (by have h := (ptsToU64_pair_eq (c.allocaBase 0 + 368#64) 0#64 encBuf).symm; simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) with [hab368_pair] as [ha368 ha376]
    iMod (by have h := forget_hdr24 (c.allocaBase 0 + 368#64) 0#64 encBuf 0#64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h) with [ha368 ha376 hab384_8] as hab368_u24
    wp_branch hne
    · iApply (hblk16_of_ne hne); dsimp only [P065PrevVec, P065EncState]; rw [henc0, show (encodeSessionStructure (clearPending c.sd)).length = 0 from hencBs0]; simp only [↓reduceIte]; iFrame
    · iApply (hdo_grow (heq_of_ne_false hne)); dsimp only [P065PrevVec, P065EncState]; rw [henc0, show (encodeSessionStructure (clearPending c.sd)).length = 0 from hencBs0]; simp only [↓reduceIte]; iFrame
  · simp only [henc0, ↓reduceIte]
    iDestruct hencBufRest as [hencU hencBlk]
    have hpack_vc : (ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encCap)) ∗
        ptsTo (c.allocaBase 0 + 376#64) .full (leBytes64 encBuf) ∗
        ptsTo (c.allocaBase 0 + 384#64) .full (leBytes64 0#64) ∗
        ptsToUninit encBuf encCap) ⊢ VecU8CapOwn (c.allocaBase 0 + 368#64) encBuf encCap [] := by
      iStart as [h1 [h2 [h3 h4]]]
      dsimp only [VecU8CapOwn, List.length_nil, ptsToU64]
      iSplit; · exact ⟨by have := c.hab0_bnd; bv_omega, by omega, by omega, by rw [hencCap_eq]; exact henc63, hencNe, hencBnd⟩
      simp only [Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj,
        BitVec.add_assoc, BitVec.reduceAdd]
      iFrame
    iDestruct (hpack_vc) with [hab368_8 hab376_8 hab384_8 hencU] as hvc
    v2_call_c 7 g2 g1 (sessionStructureEncodeRawSpec m.Block (c.allocaBase 0) (c.allocaBase 0 + 368#64) encBuf .full encCap (clearPending c.sd) [])
      (c.codecs.encode_raw_ok (c.allocaBase 0) (c.allocaBase 0 + 368#64) encBuf .full encCap (clearPending c.sd) [])
      stack (dsimp only [p065SubStack, sessionStructureEncodeRawSpec]; exact Nat.le_max_left _ _)
    dsimp only [sessionStructureEncodeRawSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hsd hvc]
    · iSplit; · exact ⟨rfl, rfl, by rw [hencCap_eq, hencLen_eq]; simp, fun p hp => by simp [clearPending] at hp⟩
      iFrame
    iIntros %_encRet [hsd hvc]
    iDestruct (show VecU8CapOwn (c.allocaBase 0 + 368#64) encBuf encCap ([] ++ encBs) ⊢
        ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
        ptsTo (c.allocaBase 0 + 384#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
        ptsTo encBuf .full encBs ∗
        ptsToUninit (encBuf + BitVec.ofNat 64 encBs.length) (encCap - encBs.length) by
      dsimp only [VecU8CapOwn, List.nil_append, ptsToU64]
      iStart as [%_hvc [hc [hb [hl [hd hu]]]]]
      iDestruct (show (ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encCap)) ∗
          ptsTo ((c.allocaBase 0 + 368#64) + 8#64) .full (leBytes64 encBuf)) ⊢
          ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) from
        Entails.of_eq (ptsToU64_pair_eq (c.allocaBase 0 + 368#64) (BitVec.ofNat 64 encCap) encBuf))
        with [hc hb] as hpair
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; iFrame)
      with [hvc] as [hab368_pair [hab384_8 [hencMem hencU']]]
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551592) = 368#64 from rfl]
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551608) = 384#64 from rfl]
    wp_steps; rw [show BitVec.ofNat 64 (392 + 18446744073709551584) = 360#64 from rfl]
    wp_steps; rw [leBytes128_pair64]
    iDestruct (Entails.of_eq (by have h := (ptsToU64_pair_eq (c.allocaBase 0 + 368#64) (BitVec.ofNat 64 encCap) encBuf).symm; simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) with [hab368_pair] as [ha368 ha376]
    iMod (by have h := forget_hdr24 (c.allocaBase 0 + 368#64) (BitVec.ofNat 64 encCap) encBuf (BitVec.ofNat 64 encBs.length); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h) with [ha368 ha376 hab384_8] as hab368_u24
    wp_branch hne
    · iApply (hblk16_of_ne hne); dsimp only [P065PrevVec, P065EncState]; simp only [henc0, ↓reduceIte]; iFrame
    · iApply (hdo_grow (heq_of_ne_false hne)); dsimp only [P065PrevVec, P065EncState]; simp only [henc0, ↓reduceIte]; iFrame

private def P065HeadPre (pBuf : BitVec 64) (pCap : Nat) : SepProp :=
  P065PrevVec c pBuf pCap ∗
  ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (c.recPtr + 32#64) .full c.tail336 ∗
  RustVecU8Own m.Block (c.allocaBase 0) .full c.sd.localIdentityPublic ∗
  RustVecU8Own m.Block (c.allocaBase 0 + 0x18#64) .full c.sd.remoteIdentityPublic ∗
  RustVecU8Own m.Block (c.allocaBase 0 + 0x30#64) .full c.sd.rootKey ∗
  VecProtoChainOwn m.Block (c.allocaBase 0 + 0x48#64) .full c.sd.receiverChains ∗
  RustVecU8Own m.Block (c.allocaBase 0 + 0x60#64) .full c.sd.aliceBaseKey ∗
  RustVecU8Own m.Block (c.allocaBase 0 + 0x78#64) .full c.sd.pqRatchetState ∗
  OptProtoChainOwn m.Block (c.allocaBase 0 + 0x90#64) .full c.sd.senderChain ∗
  ptsToU32 (c.allocaBase 0 + 328#64) .full c.sd.sessionVersion ∗
  ptsToU32 (c.allocaBase 0 + 332#64) .full c.sd.previousCounter ∗
  ptsToU32 (c.allocaBase 0 + 336#64) .full c.sd.remoteRegistrationId ∗
  ptsToU32 (c.allocaBase 0 + 340#64) .full c.sd.localRegistrationId ∗
  ptsToUninit (c.allocaBase 0 + 344#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 24

private theorem p065_blk8 (pBuf : BitVec 64) (pCap : Nat)
    (hp63 : pCap < 2 ^ 63) (hp24_63 : 24 * pCap < 2 ^ 63)
    (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hp1Le : c.prev1.length ≤ pCap) (hp1Lt : 40 ≤ c.prev.length → c.prev1.length < pCap)
    (hp1Eq : c.prev.length ≤ 39 → c.prev1.length = c.prev.length)
    (t40 t24 : List (BitVec 8)) (pkbW : BitVec 64) (ht40 : t40.length = 40) (ht24 : t24.length = 24) :
    (□ ctx ∗ (P065HeadPre c pBuf pCap ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsTo (c.allocaBase 0 + 248#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.allocaBase 0 + 256#64) .full t40 ∗
      ptsTo (c.allocaBase 0 + 296#64) .full (leBytes64 pkbW) ∗
      ptsTo (c.allocaBase 0 + 304#64) .full t24)) ⊢
    c.wp 8 [.i64 vecNoneNicheWord, .i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  have hsd_ab : (c.allocaBase 0).toNat + 344 ≤ 2 ^ 64 := by have := c.hab0_bnd; omega
  have hencLen_eq : (encodeSessionStructure (clearPending c.sd)).length = sessionStructureEncodedLen (clearPending c.sd) :=
    encodeSessionStructure_length (clearPending c.sd)
  have henc63 : (encodeSessionStructure (clearPending c.sd)).length < 2 ^ 63 := by
    have := c.hbnd_curr; dsimp only [ArchiveCurrBounded] at this; have := max_malloc_req_lt_pow63; omega
  dsimp only [P065HeadPre]
  iStart as [#hctx [[hpVec [hrecTag [hrecTail [hli [hri [hrk [hrc [habk [hpq [hsc [hsv [hpc [hrr [hlr [hab344 hab368]]]]]]]]]]]]]]] [hheap [hppkW [hppkT40 [hpkbW hpkbT24]]]]]]
  wp_steps
  have hfold_sd :
      (RustVecU8Own m.Block (c.allocaBase 0) .full c.sd.localIdentityPublic ∗
        RustVecU8Own m.Block (c.allocaBase 0 + 0x18#64) .full c.sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (c.allocaBase 0 + 0x30#64) .full c.sd.rootKey ∗
        VecProtoChainOwn m.Block (c.allocaBase 0 + 0x48#64) .full c.sd.receiverChains ∗
        RustVecU8Own m.Block (c.allocaBase 0 + 0x60#64) .full c.sd.aliceBaseKey ∗
        RustVecU8Own m.Block (c.allocaBase 0 + 0x78#64) .full c.sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (c.allocaBase 0 + 0x90#64) .full c.sd.senderChain ∗
        ptsTo (c.allocaBase 0 + 248#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.allocaBase 0 + 256#64) .full t40 ∗
        ptsTo (c.allocaBase 0 + 296#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.allocaBase 0 + 304#64) .full t24 ∗
        ptsToU32 (c.allocaBase 0 + 328#64) .full c.sd.sessionVersion ∗
        ptsToU32 (c.allocaBase 0 + 332#64) .full c.sd.previousCounter ∗
        ptsToU32 (c.allocaBase 0 + 336#64) .full c.sd.remoteRegistrationId ∗
        ptsToU32 (c.allocaBase 0 + 340#64) .full c.sd.localRegistrationId) ⊢
      SessionStructureOwn m.Block (c.allocaBase 0) .full (clearPending c.sd) := by
    iStart as [x1 [x2 [x3 [x4 [x5 [x6 [x7 [x8 [x9 [x10 [x11 [x12 [x13 [x14 x15]]]]]]]]]]]]]]
    dsimp only [SessionStructureOwn, clearPending, OptPendingPreKeyOwn, OptPendingKyberOwn, ptsToU64]
    iSplit; · exact hsd_ab
    iFrame
    iSplitL [x8 x9]
    · iExists t40; iSplit; · exact ⟨by bv_omega, ht40⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; iFrame
    · iExists t24; iSplit; · exact ⟨by bv_omega, ht24⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; iFrame
  iDestruct (hfold_sd) with [hli hri hrk hrc habk hpq hsc hppkW hppkT40 hpkbW hpkbT24 hsv hpc hrr hlr] as hsd
  v2_call_c 8 g1 g1 (sessionStructureEncodedLenSpec m.Block (c.allocaBase 0) .full (clearPending c.sd))
    (session_structure_encoded_len_ctx_ok m.Block (c.allocaBase 0) .full (clearPending c.sd) c.hpl c.hsess)
    stack (dsimp only [p065SubStack, sessionStructureEncodedLenSpec]; exact Nat.le_trans (by decide : 144 ≤ 320) (Nat.le_max_left _ _))
  dsimp only [sessionStructureEncodedLenSpec, AtomSep.ABI.V2.writeGpr8]
  iSplitL [hsd]
  · iSplit; · exact ⟨rfl, by omega⟩
    iExact hsd
  iIntros %encLenRet [%hencRet hsd]; subst encLenRet
  wp_steps
  wp_branch hbz; swap; · exfalso; rw [ofNat64_bit63_false (by omega)] at hbz; cases hbz
  wp_steps
  wp_branch henc_z
  · have hz : sessionStructureEncodedLen (clearPending c.sd) = 0 := (ofNat64_eq_zero_iff (by omega)).mp henc_z
    wp_steps; wp_jump; rw [hz]
    iApply (p065_blk14 c pBuf 1#64 pCap c.physAvail c.slotsAvail 0 hp63 hp24_63 hpNe hpAl hpBnd
      (by omega) (by omega) (by omega) henc63 (by decide) (by decide) hp1Le hp1Lt hp1Eq)
    simp only [↓reduceIte]; iFrame
  · have hnz : sessionStructureEncodedLen (clearPending c.sd) ≠ 0 := by intro h0; simp [h0] at henc_z
    wp_steps
    v2_call_c 2 g0 g0 rustNoAllocShimSpec (rust_no_alloc_shim_in_runtime_ctx c.hpl.runtime c.hrt) stack (exact Nat.zero_le _)
    dsimp only [rustNoAllocShimSpec]
    iSplitL []; · iPureIntro
    iIntros _
    have hlen_tn : (BitVec.ofNat 64 (sessionStructureEncodedLen (clearPending c.sd))).toNat =
        sessionStructureEncodedLen (clearPending c.sd) := ofNat64_toNat (by omega)
    have hmax_eq : Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd)) =
        sessionStructureEncodedLen (clearPending c.sd) := Nat.max_eq_right (Nat.pos_of_ne_zero hnz)
    wp_steps
    v2_call_c 0 g2 g1 (rdlAllocSpec m.Heap m.Block c.physAvail c.slotsAvail m.mallocStackNeed)
      (rust_alloc_in_runtime_ctx m c.physAvail c.slotsAvail c.hpl.runtime c.hrt c.hm)
      stack (dsimp only [p065SubStack, rdlAllocSpec]
             exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 112))
               (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dsimp only [rdlAllocSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hheap]
    · iSplit
      · have hb := c.hbnd_curr; have hpi := c.hpa_in; have hsi := c.hsa_in
        dsimp only [ArchiveCurrBounded, archiveCurrPhys, archiveCurrSlots] at hb hpi hsi
        refine ⟨by rw [hlen_tn]; omega, by rw [hlen_tn]; omega, by decide,
          by rw [hlen_tn]; change 1 ≤ _; omega,
          by rw [hlen_tn, ← hmax_eq]; omega, by rw [hlen_tn, ← hmax_eq]; omega⟩
      iExact hheap
    iIntros %encBuf [%hencOut [hencU [hencBlk hheap']]]
    obtain ⟨hencNe, _, _, hencBnd⟩ := hencOut
    rw [hlen_tn] at hencBnd ⊢
    wp_steps
    wp_branch hoom; swap; · exfalso; simp [hencNe] at hoom
    iApply (p065_blk14 c pBuf encBuf pCap
      (c.physAvail - mallocPhysCost (sessionStructureEncodedLen (clearPending c.sd)))
      (c.slotsAvail - mallocSlotsCost (sessionStructureEncodedLen (clearPending c.sd)))
      (sessionStructureEncodedLen (clearPending c.sd)) hp63 hp24_63 hpNe hpAl hpBnd
      (by rw [hmax_eq]) (by rw [hmax_eq]) (by omega) henc63 hencNe hencBnd hp1Le hp1Lt hp1Eq)
    simp only [hnz, ↓reduceIte]; iFrame

private theorem p065_blk4 (pBuf : BitVec 64) (pCap : Nat)
    (hp63 : pCap < 2 ^ 63) (hp24_63 : 24 * pCap < 2 ^ 63)
    (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hp1Le : c.prev1.length ≤ pCap) (hp1Lt : 40 ≤ c.prev.length → c.prev1.length < pCap)
    (hp1Eq : c.prev.length ≤ 39 → c.prev1.length = c.prev.length) :
    (□ ctx ∗ (P065PrevVec c pBuf pCap ∗
      ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.recPtr + 32#64) .full c.tail336 ∗
      RustVecU8Own m.Block (c.allocaBase 0) .full c.sd.localIdentityPublic ∗
      SessionTail320Own m.Block (c.allocaBase 0 + 0x18#64) .full c.sd ∗
      ptsToUninit (c.allocaBase 0 + 344#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 24 ∗
      m.Heap c.physAvail c.slotsAvail)) ⊢
    c.wp 4 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  have hst_free : m.freeStackNeed ≤ p065SubStack m := by
    dsimp only [p065SubStack]
    have h1 : 128 + m.freeStackNeed ≤ Nat.max 320 (Nat.max (128 + m.freeStackNeed)
        (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hblk6 : ∀ (t40 : List (BitVec 8)) (ppkW : BitVec 64), t40.length = 40 →
      (□ ctx ∗ (P065HeadPre c pBuf pCap ∗ m.Heap c.physAvail c.slotsAvail ∗
        ptsTo (c.allocaBase 0 + 248#64) .full (leBytes64 ppkW) ∗
        ptsTo (c.allocaBase 0 + 256#64) .full t40 ∗
        OptPendingKyberOwn m.Block (c.allocaBase 0 + 296#64) .full c.sd.pendingKyberPreKey)) ⊢
      c.wp 6 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 c.prev1.length), .i64 (BitVec.ofNat 64 c.cap)] := by
    dsimp only [P065Ctx.wp]
    intro t40 ppkW ht40
    iStart as [#hctx [hhead [hheap [hppkW [hppkT40 hpkb]]]]]
    iMod (open_pkb_for_clear m.Block (c.allocaBase 0 + 296#64) c.sd.pendingKyberPreKey)
      with [hpkb] as ⟨%pkbW, %pkbOpt, hpkbW, hpkbRest⟩
    wp_steps
    cases pkbOpt with
    | none =>
      dsimp only; iDestruct hpkbRest as ⟨%t24, %hp, hpkbT24⟩
      wp_branch hlt
      · iApply (p065_blk8 c pBuf pCap hp63 hp24_63 hpNe hpAl hpBnd hp1Le hp1Lt hp1Eq t40 t24 pkbW ht40 hp.2); iFrame
      · exfalso; rw [AtomSep.conditionHolds_LT_subPState, hp.1] at hlt; cases hlt
    | some kp =>
      rcases kp with ⟨kBuf, kCap⟩
      dsimp only; iDestruct hpkbRest as ⟨%t16, %hp, hkBuf, hkT16, hkU, hkBlk⟩
      obtain ⟨rfl, hk0, hk63, hkNe, hslt, ht16⟩ := hp
      wp_branch hlt
      · exfalso; rw [AtomSep.conditionHolds_LT_subPState, hslt] at hlt; cases hlt
      · wp_steps
        v2_call_c 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block kBuf kCap c.physAvail c.slotsAvail m.freeStackNeed)
          (dealloc_no_refund_in_runtime_ctx m kBuf kCap c.physAvail c.slotsAvail c.hpl c.hrt c.hm)
          stack (dsimp only [freeBlockNoRefundSpec]; exact hst_free)
        dsimp only [freeBlockNoRefundSpec, AtomSep.ABI.V2.writeGpr8]
        iSplitL [hkU hkBlk hheap]
        · iSplit; · exact ⟨rfl, hkNe⟩
          iFrame
        iIntros hheap
        wp_steps; wp_jump
        iDestruct (ptsTo_join_at (c.allocaBase 0 + BitVec.ofNat 64 (296 + 8)) (c.allocaBase 0 + BitVec.ofNat 64 (296 + 16))
          (leBytes64 kBuf) t16 (by rw [AtomSep.Pure.leBytes64_length]; bv_omega) (by simp [ht16])) with [hkBuf hkT16] as hpkbT24
        iApply (p065_blk8 c pBuf pCap hp63 hp24_63 hpNe hpAl hpBnd hp1Le hp1Lt hp1Eq
          t40 (leBytes64 kBuf ++ t16) (BitVec.ofNat 64 kCap) ht40 (by simp [ht16]))
        iFrame
  iStart as [#hctx [hpVec [hrecTag [hrecTail [hli [htail320 [hab344 [hab368 hheap]]]]]]]]
  iDestruct (show (P065PrevVec c pBuf pCap ∗ ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.recPtr + 32#64) .full c.tail336 ∗ RustVecU8Own m.Block (c.allocaBase 0) .full c.sd.localIdentityPublic ∗
      SessionTail320Own m.Block (c.allocaBase 0 + 0x18#64) .full c.sd ∗
      ptsToUninit (c.allocaBase 0 + 344#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 24) ⊢
      P065HeadPre c pBuf pCap ∗ OptPendingPreKeyOwn m.Block (c.allocaBase 0 + 248#64) .full c.sd.pendingPreKey ∗
      OptPendingKyberOwn m.Block (c.allocaBase 0 + 296#64) .full c.sd.pendingKyberPreKey by
    dsimp only [SessionTail320Own, P065HeadPre]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iStart as [a [b [d [e [t [f g]]]]]]
    iDestruct t as [t1 [t2 [t3 [t4 [t5 [t6 [t7 [t8 [t9 [t10 [t11 t12]]]]]]]]]]]
    iFrame) with [hpVec hrecTag hrecTail hli htail320 hab344 hab368] as [hhead [hppk hpkb]]
  iMod (open_ppk_for_clear m.Block (c.allocaBase 0 + 248#64) c.sd.pendingPreKey)
    with [hppk] as ⟨%ppkW, %ppkOpt, hppkW, hppkRest⟩
  wp_steps
  cases ppkOpt with
  | none =>
    dsimp only; iDestruct hppkRest as ⟨%t40, %hp, hppkT40⟩
    wp_branch hlt
    · iApply (hblk6 t40 ppkW hp.2); iFrame
    · exfalso; rw [AtomSep.conditionHolds_LT_subPState, hp.1] at hlt; cases hlt
  | some bp =>
    rcases bp with ⟨bBuf, bCap⟩
    dsimp only; iDestruct hppkRest as ⟨%t32, %hp, hbBuf, hbT32, hbU, hbBlk⟩
    obtain ⟨rfl, hb0, hb63, hbNe, hslt, ht32⟩ := hp
    wp_branch hlt
    · exfalso; rw [AtomSep.conditionHolds_LT_subPState, hslt] at hlt; cases hlt
    · wp_steps
      v2_call_c 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block bBuf bCap c.physAvail c.slotsAvail m.freeStackNeed)
        (dealloc_no_refund_in_runtime_ctx m bBuf bCap c.physAvail c.slotsAvail c.hpl c.hrt c.hm)
        stack (dsimp only [freeBlockNoRefundSpec]; exact hst_free)
      dsimp only [freeBlockNoRefundSpec, AtomSep.ABI.V2.writeGpr8]
      iSplitL [hbU hbBlk hheap]
      · iSplit; · exact ⟨rfl, hbNe⟩
        iFrame
      iIntros hheap
      wp_steps; wp_jump
      iDestruct (ptsTo_join_at (c.allocaBase 0 + BitVec.ofNat 64 (248 + 8)) (c.allocaBase 0 + BitVec.ofNat 64 (248 + 16))
        (leBytes64 bBuf) t32 (by rw [AtomSep.Pure.leBytes64_length]; bv_omega) (by simp [ht32])) with [hbBuf hbT32] as hppkT40
      iApply (hblk6 (leBytes64 bBuf ++ t32) (BitVec.ofNat 64 bCap) (by simp [ht32]))
      iFrame

private theorem p065_blk2_drop (pBuf : BitVec 64) (pCap : Nat)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24_63 : 24 * pCap < 2 ^ 63)
    (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (h40 : 40 ≤ c.prev.length) :
    (□ ctx ∗ (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
      RustVecU8SliceOwn m.Block pBuf .full c.prev ∗
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
      m.Block pBuf (24 * pCap) ∗
      ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.recPtr + 32#64) .full c.tail336 ∗
      RustVecU8Own m.Block (c.allocaBase 0) .full c.sd.localIdentityPublic ∗
      SessionTail320Own m.Block (c.allocaBase 0 + 0x18#64) .full c.sd ∗
      ptsToUninit (c.allocaBase 0 + 344#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 24 ∗
      m.Heap c.physAvail c.slotsAvail)) ⊢
    c.wp 2 [.i64 (BitVec.ofNat 64 c.prev.length), .i64 c.recPtr, .i64 (BitVec.ofNat 64 c.cap)] := by
  dsimp only [P065Ctx.wp]
  have hst_free : m.freeStackNeed ≤ p065SubStack m := by
    dsimp only [p065SubStack]
    have h1 : 128 + m.freeStackNeed ≤ Nat.max 320 (Nat.max (128 + m.freeStackNeed)
        (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hp1 : c.prev1 = c.prev.dropLast := by simp [P065Ctx.prev1, h40]
  have hp1_len : c.prev1.length = c.prev.length - 1 := by simp [hp1]
  have hpCap_nz : pCap ≠ 0 := by omega
  iStart as [#hctx [hpCap [hpBuf [hpLen [hslice [huninit [hpBlk [hliCap [hsrc336 [hli_ab0 [htail320' [hab344 [hab368 hheap]]]]]]]]]]]]]
  have hsplit_last := rustVecU8SliceOwn_split_at m.Block .full c.prev (by omega : c.prev.length - 1 < c.prev.length) pBuf (by omega)
  have hdrop_nil : c.prev.drop (c.prev.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have htake_eq : c.prev.take (c.prev.length - 1) = c.prev1 := by rw [hp1, List.dropLast_eq_take]
  rw [hdrop_nil, htake_eq] at hsplit_last
  dsimp only [RustVecU8SliceOwn] at hsplit_last
  rw [AtomSep.sepConj_emp] at hsplit_last
  iDestruct (Entails.of_eq hsplit_last) with [hslice] as [hslice1 hlastVec]
  iDestruct (open_rustVecU8_full m.Block (pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1))) c.prev[c.prev.length - 1])
    with [hlastVec] as ⟨%lCap, %lBuf, %hlPure, hlCap, hlBuf, hlLen, hlRest⟩
  obtain ⟨_, hlLe, hl63, hlNe, hlBnd⟩ := hlPure
  wp_steps
  rw [ofNat64_sub_one (by omega) (by omega),
      show BitVec.zeroExtend 64 (24#32 : BitVec 32) = BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) from rfl,
      mul24_madd_eq pBuf (by omega : 24 * (c.prev.length - 1) < 2 ^ 63)]
  generalize hlastEq : pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1)) = lastPtr
  have hln8 : pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1) + 8) = lastPtr + 8#64 := by rw [← hlastEq]; bv_omega
  have hln16 : pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1) + 16) = lastPtr + 16#64 := by rw [← hlastEq]; bv_omega
  rw [hln8, hln16]
  wp_steps
  have hmerge_u : (ptsToUninit lastPtr 24 ∗
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length))) ⊢
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (pCap - c.prev1.length)) := by
    rw [← hlastEq, hp1_len, show 24 * (pCap - (c.prev.length - 1)) = 24 + 24 * (pCap - c.prev.length) by omega,
        ptsToUninit_add (by omega),
        show (pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1))) + 24#64 = pBuf + BitVec.ofNat 64 (24 * c.prev.length) by bv_omega]
    exact Entails.rfl
  have h4 := p065_blk4 c pBuf pCap hp63 hp24_63 hpNe hpAl hpBnd
    (by rw [hp1_len]; omega) (fun _ => by rw [hp1_len]; omega) (fun hle => by omega)
  dsimp only [P065PrevVec] at h4
  simp only [hpCap_nz, ↓reduceIte] at h4
  wp_branch hhi
  · have hl0 : lCap = 0 := by
      by_contra hnz
      have hfalse := cmn3_hi_false (by omega : 1 ≤ lCap) hl63
      dsimp only [Arm64.ConditionHolds] at hfalse hhi; rw [hfalse] at hhi; cases hhi
    simp only [hl0, ↓reduceIte]
    iMod (forget_hdr24 lastPtr (BitVec.ofNat 64 0) lBuf (BitVec.ofNat 64 c.prev[c.prev.length - 1].length))
      with [hlCap hlBuf hlLen] as hlastU
    iDestruct (hmerge_u) with [hlastU huninit] as huninit'
    rw [← hp1_len]; iApply (h4); iFrame
  · have hl_nz : lCap ≠ 0 := by intro h0; subst h0; revert hhi; decide
    simp only [hl_nz, ↓reduceIte]
    iDestruct hlRest as [hlBs [hlU hlBlk]]
    iMod (forget_vec_buf lBuf c.prev[c.prev.length - 1] lCap hlLe hlBnd) with [hlBs hlU] as hlBufU
    iDestruct (Entails.rfl) with [hpCap hpBuf hpLen hslice1 huninit hpBlk hliCap hsrc336 hli_ab0 htail320' hab344 hab368] as hframe
    wp_steps
    v2_call_c 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block lBuf lCap c.physAvail c.slotsAvail m.freeStackNeed)
      (dealloc_no_refund_in_runtime_ctx m lBuf lCap c.physAvail c.slotsAvail c.hpl c.hrt c.hm)
      stack (dsimp only [freeBlockNoRefundSpec]; exact hst_free)
    dsimp only [freeBlockNoRefundSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hlBufU hlBlk hheap]
    · iSplit; · exact ⟨rfl, hlNe⟩
      iFrame
    iIntros hheap
    wp_steps; wp_jump
    iDestruct hframe as [hpCap hpBuf hpLen hslice1 huninit hpBlk hliCap hsrc336 hli_ab0 htail320' hab344 hab368]
    iMod (forget_hdr24 lastPtr (BitVec.ofNat 64 lCap) lBuf (BitVec.ofNat 64 c.prev[c.prev.length - 1].length))
      with [hlCap hlBuf hlLen] as hlastU
    iDestruct (hmerge_u) with [hlastU huninit] as huninit'
    rw [← hp1_len]; iApply (h4); iFrame

/-! ## 4. Top-Level `P065` VDec V2 Contract -/

end P065Proofs

private theorem p065_noGot : protoRecArchiveInnerMachCFG.gotTargets = [] := by decide +kernel
private theorem p065_entry0 : protoRecArchiveInnerMachCFG.entryOff = 0 := by decide +kernel
private theorem p065_chkShape :
    VDec.V2.checkFnCallSpecShape protoRecArchiveInnerMachCFG protoRecArchiveInnerHints protoRecArchiveInnerIR
      (CallSig.c 1 1 0).argLocs (CallSig.c 1 1 0).retLocs = true := by decide +kernel
private theorem p065_strong : VDec.V2.allSigsStrong protoRecArchiveInnerMachCFG.symSigs = true := by decide +kernel

public section

/-- Top-level `0-sorry` VDec V2 contract for `P065` `SessionRecord::archive_current_state_inner`. -/
theorem archive_current_state_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr archiveCurrentStateInnerAtom.id) ctx
      (archiveCurrentStateInnerSpec m recPtr prev curr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded archiveCurrentStateInnerAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let callSpec : CallSpec := .fn1 (stackNeed := 464 + p065SubStack m)
    (pre := fun a0 =>
      ⌜a0 = recPtr ∧ ArchiveCurrBounded curr ∧
        archiveCurrPhys curr ≤ physAvail ∧ archiveCurrSlots curr ≤ slotsAvail⌝ ∗
      SessionRecordRawOwn m.Block recPtr .full prev curr ∗ m.Heap physAvail slotsAvail)
    (post := fun _ r0 =>
      ∃ₛ pa sa : Nat,
        ⌜r0 = (if curr.isSome then 1#64 else 0#64) ∧
          physAvail - archiveCurrPhys curr ≤ pa ∧ slotsAvail - archiveCurrSlots curr ≤ sa⌝ ∗
        SessionRecordRawOwn m.Block recPtr .full (promotePrev prev curr) none ∗ m.Heap pa sa)
  refine abiCallOk_of_fnSpecAt_conseq (spec := callSpec) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) ?_
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack archiveCurrentStateInnerAtom
    protoRecArchiveInnerMachCFG protoRecArchiveInnerHints protoRecArchiveInnerIR callSpec (p065SubStack m)
    hcode hven protoRecArchiveInner_decompiled ?_ rfl
    p065_noGot p065_entry0
    (by simp [VDec.Lift.FrameLayout.allAllocasNonNull, protoRecArchiveInnerHints])
    p065_chkShape p065_strong
  v2_start as [#hctx [hpre hab0]]
  have hab0_bnd : (allocaBase 0).toNat + 392 ≤ 2 ^ 64 := Nat.le_trans (hab 0 392 rfl).2 (by decide)
  dsimp only [callSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, CallSig.c]
  iDestruct hpre as [%hpure [hrec hheap]]
  obtain ⟨hx0, hbnd_curr, hpa_in, hsa_in⟩ := hpure; subst a0
  iDestruct (show SessionRecordRawOwn m.Block recPtr .full prev curr ⊢
      ⌜recPtr.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block recPtr .full prev ∗
      OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr from Entails.rfl)
    with [hrec] as [%hrec368 [hprevVec hcurr]]
  cases curr with
  | none =>
    iDestruct (show OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full none ⊢
        ∃ₛ tail336 : List (BitVec 8), ⌜(recPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 ∧ tail336.length = 336⌝ ∗
          ptsTo (recPtr + 0x18#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo ((recPtr + 0x18#64) + 8#64) .full tail336 from Entails.rfl)
      with [hcurr] as ⟨%tail336, %htPure, htag, htail336Mem⟩
    wp_steps
    wp_branch hbeq; swap; · exfalso; simp [vecNoneNicheWord] at hbeq
    wp_steps; wp_ret
    iExists physAvail, slotsAvail
    dsimp only [promotePrev, archiveCurrPhys, archiveCurrSlots, Option.isSome]
    iSplit; · exact ⟨by decide, by omega, by omega⟩
    iSplitR [hheap]; swap; · iExact hheap
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
    iSplit; · exact hrec368
    iSplitL [hprevVec]; · iExact hprevVec
    iExists tail336; iSplit; · exact htPure
    rw [show (recPtr + 0x18#64) + 8#64 = recPtr + BitVec.ofNat 64 (24 + 8) by bv_omega]; iFrame
  | some sd =>
    iDestruct (show OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full (some sd) ⊢
        ⌜(recPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own m.Block (recPtr + 0x18#64) .full sd.localIdentityPublic ∗
        SessionTail320Own m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd by
      dsimp only [OptSessionStructureOwn]; exact Entails.of_eq (sessionStructure_eq_head_tail320 _ _ _ _))
      with [hcurr] as [%_h344 [hli htail320]]
    iDestruct (open_rustVecU8_full m.Block (recPtr + 0x18#64) sd.localIdentityPublic)
      with [hli] as ⟨%cap, %bufPtr, %hliPure, hliCap, hliBuf, hliLen, hliRest⟩
    obtain ⟨_, hliLe, hli63, hliNe, hliBnd⟩ := hliPure
    have hrel336 := reloc_pair
      (reloc_ptsTo .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
      (reloc_sessionTail320 m.Block .full sd) ((recPtr + 0x18#64) + 8#64) (allocaBase 0 + 8#64)
      (by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          simp only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd]; omega)
    dsimp only at hrel336
    simp only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd] at hrel336
    rw [show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl,
        show ((recPtr + 0x18#64) + 8#64) + 16#64 = (recPtr + 0x18#64) + 0x18#64 by bv_omega,
        show (allocaBase 0 + 8#64) + 16#64 = allocaBase 0 + 0x18#64 by bv_omega] at hrel336
    iDestruct (ptsTo_join_at ((recPtr + 0x18#64) + 8#64) ((recPtr + 0x18#64) + 16#64)
      (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length))
      (by simp) (by simp)) with [hliBuf hliLen] as hpairSrc
    iDestruct (hrel336) with [hpairSrc htail320] as ⟨%tail336, %htail336_len, hsrc336, hrelocBack⟩
    iDestruct (show ptsToUninit (allocaBase 0) 392 ⊢
        ptsToUninit (allocaBase 0) 8 ∗ ptsToUninit (allocaBase 0 + 8#64) 336 ∗
        ptsToUninit (allocaBase 0 + 344#64) 24 ∗ ptsToUninit (allocaBase 0 + 368#64) 24 by
      have h : ptsToUninit (allocaBase 0) 392 =
          (ptsToUninit (allocaBase 0) 8 ∗ ptsToUninit (allocaBase 0 + 8#64) 336 ∗
            ptsToUninit (allocaBase 0 + 344#64) 24 ∗ ptsToUninit (allocaBase 0 + 368#64) 24) := by
        conv_lhs =>
          rw [show (392 : Nat) = 368 + 24 from rfl, ptsToUninit_add (by decide),
              show (368 : Nat) = 344 + 24 from rfl, ptsToUninit_add (by decide),
              show (344 : Nat) = 8 + 336 from rfl, ptsToUninit_add (by decide)]
        simp only [sepConj_assoc]
      exact Entails.of_eq h) with [hab0] as [hab0_8 [hab0_336 [hab344 hab368]]]
    wp_steps
    wp_branch hbeq; · exfalso; simp [ofNat64_add_one_ne_zero hli63] at hbeq
    wp_steps
    rw [show recPtr + BitVec.ofNat 64 (24 + 8) = recPtr + 32#64 by bv_omega]
    v2_call_c 4 g3 g1 (memcpyUninitSpec .full tail336)
      (AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full tail336 hpl.runtime.sym_memcpy))
      stack (exact Nat.zero_le _)
    dsimp only [memcpyUninitSpec, AtomSep.ABI.V2.writeGpr8]
    iSplitL [hab0_336 hsrc336]
    · iSplit; · exact ⟨by change tail336.length = 336; exact htail336_len, by bv_omega, by bv_omega⟩
      change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit (allocaBase 0 + 8#64) 336 ∗ ptsTo (recPtr + 32#64) .full tail336)
      iFrame
    iIntros %_mcRet [hab336Mem [hsrc336 %_hmc]]
    iApplyWand hrelocBack hab336Mem as hrelocOut
    iDestruct hrelocOut as [habPair htail320']
    iDestruct (show ptsTo (allocaBase 0 + 8#64) .full
          (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ⊢
        ptsToU64 (allocaBase 0 + 8#64) .full bufPtr ∗
        ptsToU64 (allocaBase 0 + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) by
      have h := (ptsToU64_pair_eq (allocaBase 0 + 8#64) bufPtr (BitVec.ofNat 64 sd.localIdentityPublic.length)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h) with [habPair] as [hab8 hab16]
    have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := allocaBase 0) (bufPtr := bufPtr)
      (dq := .full) (cap := cap) (bs := sd.localIdentityPublic) ⟨by omega, hliLe, hli63, hliNe, hliBnd⟩
    simp only [↓reduceIte] at hpack_li
    iDestruct (hpack_li) with [hab0_8 hab8 hab16 hliRest] as hli_ab0
    iDestruct (show RustVecVecU8Own m.Block recPtr .full prev ⊢
        ∃ₛ pCap : Nat, ∃ₛ pBuf : BitVec 64,
          ⌜recPtr.toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ pCap ∧ pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧
            pBuf ≠ 0#64 ∧ pBuf.toNat % 8 = 0 ∧ pBuf.toNat + 24 * pCap ≤ 2 ^ 64⌝ ∗
          ptsTo recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
          ptsTo (recPtr + 8#64) .full (leBytes64 pBuf) ∗
          ptsTo (recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
          if pCap = 0 then emp
          else RustVecU8SliceOwn m.Block pBuf .full prev ∗
            ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
            m.Block pBuf (24 * pCap) by dsimp only [RustVecVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl)
      with [hprevVec] as ⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩
    obtain ⟨hrec24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩ := hpPure
    wp_steps
    let c : P065Ctx (ctx := ctx) m :=
      { codecs, hmemmove, hpl, halloc, hsess, hrt, hm, allocaBase,
        tailPost := fun rv => callSpec.post [AbiVal.gpr recPtr] (VDec.V2.abiValsOfVals rv),
        recPtr, prev, sd, tail336, physAvail, slotsAvail, cap,
        hrec_nz, hrec_al, hrec368, hrec24, hab0_bnd, htail336 := htail336_len, hli63,
        hbnd_curr, hpa_in, hsa_in }
    have hls_iff : Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 prev.length) 39#64) = true ↔
        prev.length ≤ 39 := by
      have h1 : (BitVec.ofNat 64 prev.length).toNat = prev.length := ofNat64_toNat (by omega)
      dsimp only [Arm64.ConditionHolds]
      rw [AtomSep.subPState_c, AtomSep.subPState_z]
      simp only [BitVec.le_def, h1, show (39#64 : BitVec 64).toNat = 39 from rfl,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
        beq_iff_eq, BitVec.toNat_eq]
      constructor
      · intro h; rcases h with h | h <;> omega
      · intro h; by_cases he : prev.length = 39
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
    wp_branch hle39
    · have h39 : prev.length ≤ 39 := hls_iff.mp hle39
      have hp1 : c.prev1 = prev := by simp [c, P065Ctx.prev1, show ¬(40 ≤ prev.length) by omega]
      have h4 := p065_blk4 c pBuf pCap hp63 hp24_63 hpNe hpAl hpBnd
        (by rw [hp1]; omega) (fun h40 => by change 40 ≤ prev.length at h40; omega) (fun _ => by rw [hp1])
      dsimp only [P065PrevVec] at h4
      rw [hp1] at h4
      iApply (h4); iFrame
    · have h40 : 40 ≤ prev.length := by
        by_contra hlt; have := hls_iff.mpr (by omega : prev.length ≤ 39); rw [hle39] at this; cases this
      have hpCap_nz : pCap ≠ 0 := by omega
      simp only [hpCap_nz, ↓reduceIte]
      iDestruct hpRest as [hslice [huninit hpBlk]]
      iApply (p065_blk2_drop c pBuf pCap hpLe hp63 hp24_63 hpNe hpAl hpBnd h40); iFrame

end

end LibsignalBinary.Proofs.Protocol.SessionRecord2c
