/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Archived-Session `senderChain` Step (`Cli.HandshakeDecryptPrekeyPrev2c`)

Provides `cst16Off20Val`, `pack_empty_vec_chain`, `pack_empty_protoChainHdr`, and
`ss_step_opt_chain_b323` (`senderChain`, tag `0x32#8`, `b323 -> b342 -> b343 -> b344 -> b323`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  sepConj_emp sepExists_intro pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Generated.Cli (libsignal_cli_handshake_cst16_off20Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord OptProtoChainKeyOwn ProtoChainData OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs ab0_bound ab0_mod8
  mdp_envs_rhs mdp_wp_abi_1
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (
  mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeDelimited encodeChainRaw encodeOptChain optChainDecodePhys optChainDecodeSlots
  ProtoChainSmall64Bounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (chainMergeSubStack_le)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 (
  EmptyProtoChainHdrOwn handshakeChainMergeFreshSpec handshake_chain_merge_fresh_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  cst16_20_u128_split mdpPrevLoopArgs mdp_step_tag_b323
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. `cst16_off20` Constant & `Chain` / `Vec<Chain>` Spatial Packing Helpers -/

/-- `128`-bit `.rodata` constant `[0#64, -1#64]` cached at `ab 0 + 0xd0` (`sp + #208`). -/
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

/-! ## 2. `senderChain` (`Option<Chain>`, tag `0x32#8`, `b323 -> b342 -> b343 -> b344 -> b323`) -/

local instance instMdpElimUninitBlk323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 323 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 18446744073709551464#64, []), (.bin .add .w64, [7, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk342 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 342 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.allocaAddr 0 2512, [])] .w64 0 _ (by rfl) (by rfl)

set_option maxHeartbeats 400000 in
/-- Steps `encodeOptChain optCh` (`None` or `Some ch` at tag `0x32#8`) from `b323` back to `b323`. -/
theorem ss_step_opt_chain_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (optCh : Option ProtoChainData) (rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (hbody24 : ∀ ch, optCh = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hch_b : ∀ ch, optCh = some ch → ProtoChainSmall64Bounded ch)
    (hlen62 : (encodeOptChain optCh ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + optChainDecodePhys pops optCh ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainDecodeSlots pops optCh ≤ sa) :
    (ctx ∗
     ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
     ptsToU64 (ab 0 + 0x9d0#64) .full vecNoneNicheWord ∗
     ptsToUninit (ab 0 + 0x9d8#64) 96 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
       (encodeOptChain optCh ++ rest) ∗
     ptsTo curPtr dq (encodeOptChain optCh ++ rest) ∗
     m.Heap pa sa ∗
     (∀ₛ (v8' v9' : BitVec 128) (pa' sa' : Nat),
       (⌜pa - optChainDecodePhys pops optCh ≤ pa' ∧
         sa - optChainDecodeSlots pops optCh ≤ sa'⌝ ∗
        ctx ∗
        ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
        OptProtoChainOwn m.Block (ab 0 + 0x9d0#64) .full optCh ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) rest ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) dq rest ∗
        ptsTo curPtr dq (encodeOptChain optCh) ∗
        m.Heap pa' sa') -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
         (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  have h9d0_104 : (ab 0 + 0x9d0#64).toNat + 104 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x9d0) (len := 104) (by decide)
  have h9d0_al : (ab 0 + 0x9d0#64).toNat % 8 = 0 :=
    ab0_mod8 hab (off := 0x9d0) (by decide) (by decide)
  cases optCh with
  | none =>
    simp only [encodeOptChain, optChainDecodePhys, optChainDecodeSlots,
      List.nil_append, List.length_nil, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_nil curPtr dq]
    ipm enter as [hctx, hc16, hniche, hu96, hcur, hpts, hheap, hk]
    ipm goal apply by mdp_materialize_post (ab 0 + 0x9d8#64) 96
    ipm goal split left [hu96]; · ipm goal exact hu96
    ipm intro pure tail96; ipm intro pure ht96; ipm intro htail96
    have hpack_none :
        (ptsToU64 (ab 0 + 0x9d0#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0x9d8#64) .full tail96) ⊢
        OptProtoChainOwn m.Block (ab 0 + 0x9d0#64) .full none := by
      dsimp only [OptProtoChainOwn]
      let q : List (BitVec 8) → SepProp := fun t =>
        ⌜(ab 0 + 0x9d0#64).toNat + 104 ≤ 2 ^ 64 ∧ t.length = 96⌝ ∗
        ptsToU64 (ab 0 + 0x9d0#64) .full vecNoneNicheWord ∗ ptsTo ((ab 0 + 0x9d0#64) + 8#64) .full t
      refine Entails.trans ?_ (sepExists_intro q tail96)
      dsimp only [q]; rw [show (ab 0 + 0x9d0#64) + 8#64 = ab 0 + 0x9d8#64 by bv_solve]
      exact pure_sepConj_intro_left ⟨h9d0_104, ht96⟩ Entails.rfl
    ipm have hopt consuming [hniche, htail96] by hpack_none
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · ipm frame
  | some ch =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    have hseg_eq : encodeOptChain (some ch) = [0x32#8] ++ (vBs ++ body) := by
      simp [encodeOptChain, encodeDelimited, body, vBs]
    have hlist_eq : encodeOptChain (some ch) ++ rest = 0x32#8 :: (vBs ++ (body ++ rest)) := by
      rw [hseg_eq]; simp
    simp only [optChainDecodePhys, optChainDecodeSlots] at hpa hsa ⊢
    rw [hlist_eq] at hlen62 ⊢
    ipm enter as [hctx, hc16, hniche, hu96, hcur, hpts, hheap, hk]
    ipm goal apply by mdp_step_tag_b323 E hab retPost tailPost a 0x32#8 50#64 2#64 5 prevBuf
      curPtr dq (vBs ++ (body ++ rest)) pa sa v8 v9 (by decide) rfl rfl (by decide) (by decide)
      (by decide) (by decide) hlen62 (by omega) (by omega)
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hcur]; · ipm goal exact hcur
    ipm goal split left [hpts]; · ipm goal exact hpts
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro pure v8_1; ipm intro pure v9_1
    ipm intro hpost1
    ipm have [hctx1, hcur1, hpts1, hheap1] from hyp hpost1
    have hsplit1 : ptsTo curPtr dq (0x32#8 :: (vBs ++ (body ++ rest))) =
        (ptsTo curPtr dq [0x32#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (body ++ rest))) :=
      ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x32#8]) (bs2 := vBs ++ (body ++ rest))
        (by simp only [List.length_cons, List.length_nil, List.length_append] at hlen62 ⊢; omega)
    ipm have [hpts_tag, hpts_tail] consuming [hpts1] by Entails.of_eq hsplit1
    have h9d8_96 : (ab 0 + 0x9d8#64).toNat + 96 ≤ 2 ^ 64 :=
      ab0_bound hab (off := 0x9d8) (len := 96) (by decide)
    have hu96_split : ptsToUninit (ab 0 + 0x9d8#64) 96 =
        (ptsToUninit (ab 0 + 0x9d8#64) 8 ∗ ptsToUninit (ab 0 + 0x9e0#64) 8 ∗
          ptsToUninit (ab 0 + 0x9e8#64) 8 ∗ ptsToUninit (ab 0 + 0x9f0#64) 8 ∗
          ptsToUninit (ab 0 + 0x9f8#64) 8 ∗ ptsToUninit (ab 0 + 0xa00#64) 8 ∗
          ptsToUninit (ab 0 + 0xa08#64) 8 ∗ ptsToUninit (ab 0 + 0xa10#64) 16 ∗
          ptsToUninit (ab 0 + 0xa20#64) 24) := by
      have h0 : ptsToUninit (ab 0 + 0x9d8#64) 96 = ptsToUninit ((ab 0 + 0x9d8#64) + 0#64) (96 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        uninit_split_at (ab 0 + 0x9d8#64) 0 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 8 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 16 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 24 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 32 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 40 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 48 8 96 (by omega) h9d8_96,
        uninit_split_at (ab 0 + 0x9d8#64) 56 16 96 (by omega) h9d8_96]
      dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
      rw [BitVec.add_zero]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [hu0, hu1a, hu1b, hu2, hu3a, hu3b, hu4, hu5, hu24] consuming [hu96] by Entails.of_eq hu96_split
    rw [show HandshakeDecryptPrekeyPrev2a.mdpPrevSwitchTarget 5 = 342 from rfl]
    dsimp only [List.singleton_append]
    ipm goal apply by mdp_materialize_post (ab 0 + 0xa20#64) 24
    ipm goal split left [hu24]; · ipm goal exact hu24
    ipm intro pure tail24; ipm intro pure ht24; ipm intro htail24
    v5_ipm_do prog_steps_block
    dsimp only [vecNoneNicheWord]
    simp only [BitVec.reduceAdd, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps)
    have hsplit_10 : ptsTo (ab 0 + 0xa10#64) .full (leBytes128 cst16Off20Val) =
        (ptsToU64 (ab 0 + 0xa10#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xa18#64) .full vecNoneNicheWord) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using cst16Off20Val_split (ab 0 + 0xa10#64)
    have hpack_hdr :
        (ptsToU64 (ab 0 + 0x9d0#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x9d8#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 0x9e0#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x9e8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 0x9f0#64) .full 1#64 ∗ ptsToU64 (ab 0 + 0x9f8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 0xa00#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xa08#64) .full 8#64 ∗
          ptsTo (ab 0 + 0xa10#64) .full (leBytes128 cst16Off20Val) ∗
          ptsTo (ab 0 + 0xa20#64) .full tail24) ⊢
        EmptyProtoChainHdrOwn m.Block (ab 0 + 0x9d0#64) := by
      rw [hsplit_10]
      have hp := pack_empty_protoChainHdr (block := m.Block) h9d0_104 ht24
      simpa only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using hp
    have hlen_cm : (vBs ++ (body ++ rest)).length < 2 ^ 62 := by
      simp only [List.length_cons, List.length_append] at hlen62 ⊢; omega
    have _hcm_le := chainMergeSubStack_le m pops
    have hb24 := hbody24 ch rfl
    have hcb := hch_b ch rfl
    ipm have hhdr consuming [H11111111, H1111111, H111111, H11111, H11, H1111, H111, H1, H, htail24] by hpack_hdr
    mdp_exec 59, 3, 3, 1,
      (handshake_chain_merge_fresh_ok m hpool pops (ab 0 + 0x9d0#64) (ab 0 + 0xbf8#64)
        (ab 0 + 0x930#64) (curPtr + 1#64) dq ch rest pa sa
        E.hpl E.hctx E.hs.runtimeCtx E.hs.runtime E.hproto),
      handshakeChainMergeFreshSpec, [hhdr, hcur1, hpts_tail, hheap1] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, rfl, h9d0_al, h9d0_104, hb24, hcb, hlen_cm, hpa, hsa⟩
      · ipm frame
    ipm intro pure r0; ipm intro hpost2
    ipm have ⟨pure pa', pure sa', pure hres2, hch, hcur2, hpts_tail2, hheap2⟩ from hyp hpost2
    rcases hres2 with ⟨hr0, hpa', hsa'⟩
    subst hr0
    mdp_step_ops
    have hlen_seg : 1 + (vBs.length + body.length) = (encodeOptChain (some ch)).length := by
      rw [hseg_eq]; simp; omega
    have hv_bd : 1 + (vBs.length + body.length) + rest.length < 2 ^ 62 := by
      simp only [List.length_cons, List.length_append] at hlen62; omega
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
    ipm have [hpts_v, hpts_rest] consuming [hpts_tail2] by Entails.of_eq hsplit2
    ipm have hpts_seg consuming [hpts_tag, hpts_v] by Entails.of_eq hcomb_seg
    ipm have hcur2 consuming [hcur2] by
      Entails.of_eq (by rw [hptr2] :
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          ((curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + body.length)) rest =
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeOptChain (some ch)).length) rest)
    rename_i v8_2 _hv8 v9_2 _hv9
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa'
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa'
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨hpa', hsa'⟩
    · dsimp only [OptProtoChainOwn]; ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
