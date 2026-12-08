/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b

/-!
# `message_decrypt_prekey` Archived-Session `senderChain` Step (`Cli.HandshakeDecryptPrekeyPrev2c`)

Provides `cst16Off20Val`, `pack_empty_vec_chain`, `pack_empty_protoChainHdr`, and
`ss_step_opt_chain_at_2148` (`senderChain`, tag `0x32#8`, `+0x2148 -> +0x21fc -> +0x2148`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit StackBelow regsOwn Reaches
  sepConj_emp sepExists_intro pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Generated.Cli (libsignal_cli_handshake_cst16_off20Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstDecodeErrorInnerOwn
  OptProtoChainKeyOwn ProtoChainData OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs liftMdpAtomOk reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeDelimited encodeChainRaw encodeOptChain optChainDecodePhys optChainDecodeSlots
  ProtoChainSmall64Bounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (chainMergeSubStack)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 (
  EmptyProtoChainHdrOwn handshakeChainMergeFreshSpec_frameX16
  handshakeChainMergeFreshSpec_frameX30 handshake_chain_merge_fresh_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrevMergeCoreAtom mdpPrevMergeCoreAtom_ok cst16_20_u128_split
  MdpMergeSavedRegs mdp_step_tag_from_2148
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b (
  mdpMergeSavedRegs_call2 mdpMergeSavedRegs_postCall
)

attribute [local simp]
  handshakeChainMergeFreshSpec_frameX16 handshakeChainMergeFreshSpec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. `cst16_off20` Constant & `Chain` / `Vec<Chain>` Spatial Packing Helpers -/

/-- `128`-bit `.rodata` constant `[0#64, -1#64]` cached at `spF + 0xd0` (`sp + #208`). -/
@[expose] def cst16Off20Val : BitVec 128 := 0xffffffffffffffff0000000000000000#128

theorem cst16Off20Val_eq :
    word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0 = cst16Off20Val := by decide

theorem cst16Off20Val_split (addr : BitVec 64) :
    ptsTo addr .full (leBytes128 cst16Off20Val) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full vecNoneNicheWord) := by
  change ptsToU128 addr .full cst16Off20Val = _
  rw [← cst16Off20Val_eq]; exact cst16_20_u128_split addr

theorem pack_empty_vec_chain {block : BitVec 64 → Nat → SepProp} {hdrPtr bufPtr : BitVec 64}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 8 = 0) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  let qVec : Nat → BitVec 64 → SepProp := fun c bp =>
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ([] : List ProtoChainData).length ≤ c ∧ c < 2 ^ 63 ∧ 104 * c < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧ bp.toNat + 104 * c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗
    ptsToU64 (hdrPtr + 8#64) .full bp ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoChainData).length) ∗
    (if c = 0 then emp
     else ProtoChainSliceOwn block bp .full [] ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (bp + BitVec.ofNat 64 (104 * ([] : List ProtoChainData).length))
            (104 * (c - ([] : List ProtoChainData).length)) ∗ block bp (104 * c)
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (qVec 0) bufPtr) (sepExists_intro (fun c => ∃ₛ bp, qVec c bp) 0))
  dsimp only [qVec]; simp only [List.length_nil, Nat.mul_zero, ↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hhdr, Nat.le_refl _, by decide, by decide, hne, hal, Nat.le_of_lt bufPtr.isLt⟩ Entails.rfl

private theorem pack_empty_opt_ck {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64}
    {tail24 : List (BitVec 8)} (hbnd : ptr.toNat + 32 ≤ 2 ^ 64) (ht24 : tail24.length = 24) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail24) ⊢
      OptProtoChainKeyOwn block ptr .full none := by
  dsimp only [OptProtoChainKeyOwn]
  let q : List (BitVec 8) → SepProp := fun t =>
    ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ t.length = 24⌝ ∗ ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full t
  exact Entails.trans (pure_sepConj_intro_left ⟨hbnd, ht24⟩ Entails.rfl) (sepExists_intro q tail24)

theorem pack_empty_protoChainHdr {block : BitVec 64 → Nat → SepProp} {base : BitVec 64}
    {tail24 : List (BitVec 8)} (hbase : base.toNat + 104 ≤ 2 ^ 64) (ht24 : tail24.length = 24) :
    (ptsToU64 base .full 0#64 ∗ ptsToU64 (base + 8#64) .full 1#64 ∗
      ptsToU64 (base + 16#64) .full 0#64 ∗ ptsToU64 (base + 24#64) .full 0#64 ∗
      ptsToU64 (base + 32#64) .full 1#64 ∗ ptsToU64 (base + 40#64) .full 0#64 ∗
      ptsToU64 (base + 48#64) .full 0#64 ∗ ptsToU64 (base + 56#64) .full 8#64 ∗
      ptsToU64 (base + 64#64) .full 0#64 ∗ ptsToU64 (base + 72#64) .full vecNoneNicheWord ∗
      ptsTo (base + 80#64) .full tail24) ⊢
      EmptyProtoChainHdrOwn block base := by
  have hck32 : (base + 72#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hck := pack_empty_opt_ck (block := block) hck32 ht24
  simp only [show (base + 72#64) + 8#64 = base + 80#64 by bv_omega] at hck
  unfold EmptyProtoChainHdrOwn
  sep_rw [hck]
  exact pure_sepConj_intro_left hbase (by sep_perm)

/-! ## 2. `senderChain` (`Option<Chain>`, tag `0x32#8`, `+0x2148 -> +0x21fc -> +0x2148`) -/

set_option maxHeartbeats 400000 in
/-- Steps `encodeOptChain optCh` (`None` or `Some ch` at tag `0x32#8`) from `+0x2148` back to `+0x2148`. -/
theorem ss_step_opt_chain_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (a : MdpArgs)
    (optCh : Option ProtoChainData) (rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hbody24 : ∀ ch, optCh = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hch_b : ∀ ch, optCh = some ch → ProtoChainSmall64Bounded ch)
    (hlen62 : (encodeOptChain optCh ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + optChainDecodePhys pops optCh ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainDecodeSlots pops optCh ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      pa - optChainDecodePhys pops optCh ≤ pa' →
      sa - optChainDecodeSlots pops optCh ≤ sa' →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
          OptProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x9d0#64) .full optCh ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) dq rest ∗
          m.Heap pa' sa' ∗
          (ptsTo curPtr dq (encodeOptChain optCh) ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
        ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗
        ptsToUninit (spF + 0x9d8#64) 96 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr (encodeOptChain optCh ++ rest) ∗
        ptsTo curPtr dq (encodeOptChain optCh ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  cases optCh with
  | none =>
    simp only [encodeOptChain, optChainDecodePhys, optChainDecodeSlots,
      List.nil_append, List.length_nil, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    refine reaches_mat_uninit (spF + 0x9d8#64) 96 (by sep_frame; exact Entails.rfl) fun tail96 ht96 => ?_
    have hpack_none :
        (ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗ ptsTo (spF + 0x9d8#64) .full tail96) ⊢
        OptProtoChainOwn m.Block (spF + 0x9d0#64) .full none := by
      dsimp only [OptProtoChainOwn]
      have h104 : (spF + 0x9d0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
      let q : List (BitVec 8) → SepProp := fun t =>
        ⌜(spF + 0x9d0#64).toNat + 104 ≤ 2 ^ 64 ∧ t.length = 96⌝ ∗
        ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗ ptsTo ((spF + 0x9d0#64) + 8#64) .full t
      refine Entails.trans ?_ (sepExists_intro q tail96)
      dsimp only [q]; rw [show (spF + 0x9d0#64) + 8#64 = spF + 0x9d8#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨h104, ht96⟩ Entails.rfl
    sep_rw [hpack_none]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; dsimp only [spF]; sep_frame)
      (hk r pa sa hs (Nat.le_refl _) (Nat.le_refl _))
  | some ch =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    have hseg_eq : encodeOptChain (some ch) = [0x32#8] ++ (vBs ++ body) := by
      simp [encodeOptChain, encodeDelimited, body, vBs]
    have hlist_eq : encodeOptChain (some ch) ++ rest = 0x32#8 :: (vBs ++ (body ++ rest)) := by
      rw [hseg_eq]; simp
    simp only [optChainDecodePhys, optChainDecodeSlots] at hpa hsa hk ⊢
    rw [hlist_eq] at hlen62 ⊢
    refine Reaches.mono_pre (by dsimp only [spF]; sep_frame) <|
      mdp_step_tag_from_2148 m pops a 0x32#8 50#64 2#64 5 0x100
        prevBuf curPtr dq (vBs ++ (body ++ rest)) rem pa sa rb0 r
        (ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
          ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗
          ptsToUninit (spF + 0x9d8#64) 96 ∗ Frame) post
        hsp0 hf_le hrem (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
        (fun base => by rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
        hlen62 (by omega) (by omega) hpl hctx pext.wire hslow hs fun rJt hsJt hx0Jt _ => ?_
    have hu96 : ptsToUninit (spF + 0x9d8#64) 96 =
        (ptsToUninit (spF + 0x9d8#64) 8 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗
          ptsToUninit (spF + 0x9f0#64) 8 ∗ ptsToUninit (spF + 0x9f8#64) 16 ∗
          ptsToUninit (spF + 0xa08#64) 8 ∗ ptsToUninit (spF + 0xa10#64) 16 ∗
          ptsToUninit (spF + 0xa20#64) 24) := by
      have h0 : ptsToUninit (spF + 0x9d8#64) 96 = ptsToUninit ((spF + 0x9d8#64) + 0#64) (96 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        uninit_split_at (spF + 0x9d8#64) 0 8 96 (by omega) (by dsimp [spF]; bv_omega),
        uninit_split_at (spF + 0x9d8#64) 8 16 96 (by omega) (by dsimp [spF]; bv_omega),
        uninit_split_at (spF + 0x9d8#64) 24 8 96 (by omega) (by dsimp [spF]; bv_omega),
        uninit_split_at (spF + 0x9d8#64) 32 16 96 (by omega) (by dsimp [spF]; bv_omega),
        uninit_split_at (spF + 0x9d8#64) 48 8 96 (by omega) (by dsimp [spF]; bv_omega),
        uninit_split_at (spF + 0x9d8#64) 56 16 96 (by omega) (by dsimp [spF]; bv_omega)]
      dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
      rw [BitVec.add_zero]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hu96]
    refine reaches_mat_uninit (spF + 0xa20#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
    refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0x100 hpl hctx mdpPrevMergeCoreAtom_ok
      (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpPrevMergeCoreAtom.id 0x138
    have hsp_j := hsJt.1; have hx24_j := hsJt.2.2.2.2.2.1; have hx27_j := hsJt.2.2.2.2.2.2.2.2.1
    have hx28_j := hsJt.2.2.2.2.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
    have hr_j : rJt =
        { rJt with
          x0 := 2#64, sp := spF, x24 := spF + 0x940#64,
          x27 := spF + 0x940#64, x28 := 1#64, x29 := spF + 0xc90#64 } := by
      cases rJt; dsimp only [spF] at hx0Jt hsp_j hx24_j hx27_j hx28_j hx29_j ⊢
      rw [hx0Jt, hsp_j, hx24_j, hx27_j, hx28_j, hx29_j]
    rw [hr_j]; dsimp only [spF, vecNoneNicheWord]
    sym_steps to 0x130
    sym_steps 2
    have hx2_eq : ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 := by bv_omega
    try rw [hx2_eq]
    rw [show BitVec.ofNat 64 (2368 + 144) = 0x9d0#64 from rfl,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
        cst16Off20Val_split ((rb0.sp - 0xcf0#64) + 0xa10#64),
        ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0x9e0#64) 0#64 0#64,
        ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0x9f8#64) 0#64 0#64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h9d0_104 : ((rb0.sp - 0xcf0#64) + 0x9d0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
    have h9d0_al : ((rb0.sp - 0xcf0#64) + 0x9d0#64).toNat % 8 = 0 := by bv_omega
    have hpack_hdr := pack_empty_protoChainHdr (block := m.Block) h9d0_104 ht24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hdr
    sep_rw [hpack_hdr]
    have hlen_cm : (encodeVarint (BitVec.ofNat 64 body.length) ++ (body ++ rest)).length < 2 ^ 62 := by
      dsimp [vBs] at hlen62; omega
    have hlen_cm_add :
        (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
          ((encodeChainRaw ch).length + rest.length) < 2 ^ 62 := by
      simpa [List.length_append, body] using hlen_cm
    have _ := hm
    have hb24 := hbody24 ch rfl
    have hcb := hch_b ch rfl
    sym_call (liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
      (handshake_chain_merge_fresh_ok m hpool pops ((rb0.sp - 0xcf0#64) + 0x9d0#64)
        ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) dq
        ch rest pa sa hpl hctx hrt_ctx hrt pext))
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›
    have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
    sym_open_inv as ⟨pa', sa', hx0_2, hpa', hsa'⟩
    have hlen_seg : 1 + (vBs.length + body.length) = (encodeOptChain (some ch)).length := by
      rw [hseg_eq]; simp; omega
    have hv_bd : 1 + (vBs.length + body.length) + rest.length < 2 ^ 62 := by
      dsimp only [vBs, body] at hlen62 ⊢
      simp only [List.length_cons, List.length_append] at hlen62
      omega
    have hseg_bd : (encodeOptChain (some ch)).length + rest.length < 2 ^ 62 := by
      rwa [← hlen_seg]
    have hptr2 : (curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + body.length) =
        curPtr + BitVec.ofNat 64 (encodeOptChain (some ch)).length := by
      rw [← hlen_seg]; exact bv_add_ofNat_assoc curPtr 1 _ (by omega)
    have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ (body ++ rest)) =
        (ptsTo (curPtr + 1#64) dq (vBs ++ body) ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChain (some ch)).length) dq rest) := by
      rw [← List.append_assoc, ← hptr2, ← List.length_append]
      exact ptsTo_append (by simp only [List.length_append]; omega)
    have hcomb_seg : (ptsTo curPtr dq [0x32#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ body)) =
        ptsTo curPtr dq (encodeOptChain (some ch)) := by
      rw [hseg_eq]
      exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x32#8]) (bs2 := vBs ++ body)
        (by simp only [List.length_singleton, List.length_append]; omega)).symm
    rw [show (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length + (encodeChainRaw ch).length =
          vBs.length + body.length from rfl, hlen_seg]
    rw [show encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ (encodeChainRaw ch ++ rest) =
          vBs ++ (body ++ rest) from rfl, hsplit2, hx0_2]
    sym_steps to 0x4c; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x2148#64
      (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
    refine Reaches.mono_pre ?_ (hk rOut pa' sa' (mdpMergeSavedRegs_postCall rOut hsJt hs2) hpa' hsa')
    dsimp only [OptProtoChainOwn]
    rw [← hcomb_seg]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
