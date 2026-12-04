/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase

/-! Shared KEM-arm helpers, fractional `AuthenticatorOwn` splitters, and pure `HeaderReceived`
decode-size lemmas for [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Qp Dfrac Entails AbiSpec AbiCallOk Reaches emp ptsTo ptsToU16 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_halve ptsTo_agree ptsTo_va_bound ptsTo_uninit_of_full ptsToUninit_add extract_pers bupd_frame_r
  sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Bytes Epoch Authenticator Chunk V1State PqRatchetState States ProtoAuthenticator
  u64ToBeBytes spqrPolyApi spqrAuthApi spqrHkdfWith spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT checkWireType decodeVarint mergeBytes skipField mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (protoPrefixStep_mergeUint64 decodeVarint_length_lt takeExact_eq_take_drop)
open CryptoVerification.SpqrV1.Top.StateSize (optRaw MergeFieldBound mergeFieldsLoop_raw_le skipField_length_le mergeMessage_raw_le mergeOptMessage_raw_le
  mergeFieldBound_vn mergeFieldBound_chain mergeFieldBound_polyDec mergeFieldBound_chKeysUnsampled mergeFieldBound_chKeysSampled
  mergeFieldBound_chHeaderSent mergeFieldBound_chCt1Received mergeFieldBound_chEkSentCt1Received mergeFieldBound_chNoHeaderReceived
  mergeFieldBound_chCt1Sampled mergeFieldBound_chEkReceivedCt1Sampled mergeFieldBound_chCt1Acknowledged mergeFieldBound_chCt2Sampled)
open LibsignalBinary.Generated.Cli (cst32_off0Atom libsignal_cli_ratchet_cst16_off20Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (coinsFillSym CoinsCodeCtx CoinsState coinsDraw coinsFillSpec coins_fill_sym_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (ratchetDoReserveAtom spqrSendCoinsAtom spqrSendCoinsJtAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn ChunkOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)

/-! ## 1. Context & Callee Extractors -/

theorem ctx_send_code {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_send_jt {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl := Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_cst32_0 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cst32_off0Atom pl := Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_cst16_off20 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded libsignal_cli_ratchet_cst16_off20Atom pl := Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_coins_code {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl := Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans (ctx_coins_code hctx) (by unfold CoinsCodeCtx; sep_cancel)) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

@[expose] def coinsFillDropSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = oldDst.length ∧ dstPtr.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗ ptsTo dstPtr .full oldDst ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ => let nowLen := min tape.length oldDst.length
    ptsTo dstPtr .full (coinsDraw tape oldDst.length).1 ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)
@[simp] theorem coinsFillDropSpec_frameX16 (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) :
    (coinsFillDropSpec pl dqTape dstPtr nextPtr oldDst tape).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem coinsFillDropSpec_frameX30 (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (oldDst tape : List (BitVec 8)) :
    (coinsFillDropSpec pl dqTape dstPtr nextPtr oldDst tape).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem ctx_coins_fill_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64)
    (oldDst tape : List (BitVec 8)) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coinsFillDropSpec pl dqTape dstPtr nextPtr oldDst tape) :=
  AbiCallOk.conseq (spec := coinsFillSpec pl dqTape dstPtr nextPtr oldDst tape)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => by dsimp only [coinsFillSpec, coinsFillDropSpec]; sep_cancel)
    (coins_fill_sym_ok dqTape dstPtr nextPtr oldDst tape hpl.coins (ctx_coins_code hctx))

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req physAvail slotsAvail sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail
@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem ctx_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hrt : RuntimeSatisfiesModule pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm)

/-! ## 2. `Reaches` Framing, Uninit Splitting, `ROData`, & `MaxLogOffCtx` Combinators -/

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full p bs)) (bupd_frame_r _ R)) hk)

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (n1 n2 : Nat) (h64 : n1 + n2 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit p n1 ∗ ptsToUninit (p + BitVec.ofNat 64 n1) n2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p (n1 + n2) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (Entails.of_eq (by rw [← ptsToUninit_add h64]))) hk
theorem reaches_materialize_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) : Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)
theorem reaches_ptsTo_va_bound64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hne : bs ≠ []) (hpull : P ⊢ ptsTo addr dq bs ∗ R)
    (hk : addr.toNat + bs.length ≤ 2 ^ 64 → Reaches onExit pc (ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc P post := by
  have hdup := extract_pers (ptsTo_va_bound (addr := addr) (dq := dq) hne)
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hdup)) ?_; rw [sepConj_assoc]
  exact Reaches.pure_left fun hva => hk (Nat.le_trans hva (by decide : Arm64.USER_VA_LIMIT ≤ 2 ^ 64))
theorem reaches_reloc_unpack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} {sz : Nat} {Own : BitVec 64 → SepProp}
    {src : BitVec 64} (hrel : Relocatable sz Own) (hsrc : src.toNat + sz ≤ 2 ^ 64)
    (hpull : P ⊢ Own src ∗ R)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Own dst) →
      Reaches onExit pc (ptsTo src .full bs ∗ H ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (hrel src hsrc))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
  rw [sepConj_assoc, sepConj_assoc]; exact Reaches.pure_left fun ⟨hlen, hpack⟩ => hk bs H hlen hpack
theorem roData_ptsTo_with_bounds {atom : ObjDataAtom} {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans hro (roDataAtomLoaded_ptsTo_bounds hnorel hlen)
theorem maxLogOff_ptsTo_with_bound {pl : LinkPlacement} {ctx : SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    ctx ⊢ ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) := by
  have hdup := extract_pers (ptsTo_va_bound (addr := pl.symAddr maxLogLevelFilterSym)
    (dq := .discarded) (bs := leBytes64 0#64) (by decide))
  refine Entails.trans hlog (Entails.trans hdup ?_); apply pure_sepConj_elim_left; intro hva
  exact pure_sepConj_intro_left (Nat.le_trans hva (by decide : Arm64.USER_VA_LIMIT ≤ 2 ^ 64)) Entails.rfl

/-! ## 3. NEON Byte-Slicing, `rev64`, `ChunkOwn`, & Fractional `AuthenticatorOwn` -/

theorem leBytes64_rev64_eq_u64ToBeBytes (w : BitVec 64) :
    leBytes64 (rev64 w) = u64ToBeBytes w := by
  unfold leBytes64 u64ToBeBytes rev64
  have hs (k : Nat) (hk : k < 8) :
      (w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++
       w.extractLsb' 32 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8).extractLsb'
         (8 * k) 8 = w.extractLsb' (56 - 8 * k) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    interval_cases k <;> interval_cases i <;> rfl
  dsimp only [List.map, List.range, List.range.loop]
  rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega),
      hs 4 (by omega), hs 5 (by omega), hs 6 (by omega), hs 7 (by omega)]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
theorem leBytes128_lo_of_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) = xs.take 16 := by rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
theorem leBytes128_hi_of_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 16) = xs.drop 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
theorem ptsToU64_pair_eq_ptsTo16 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h; exact h.symm
@[simp] theorem word64_readSlice_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]
@[simp] theorem word64_readSlice_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]
@[simp] theorem word128_leBytes64_pair (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := leBytes128_word128_exact (by simp)

theorem chunkOwn_to_parts (ptr : BitVec 64) (c : Chunk) :
    ChunkOwn ptr .full c ⊢
      ∃ₛ (c0 c1 : List (BitVec 8)),
        ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
        ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗
        ptsToU16 (ptr + 32#64) .full c.index := by
  unfold ChunkOwn; apply pure_sepConj_elim_left; intro _
  let c0 := c.data.toList.take 16
  let c1 := c.data.toList.drop 16
  have hlen : c.data.toList.length = 32 := c.data.2
  have hc0 : c0.length = 16 := by simp [c0, hlen]
  have hc1 : c1.length = 16 := by simp [c1, hlen]
  have hcat : c.data.toList = c0 ++ c1 := (List.take_append_drop 16 c.data.toList).symm
  have hsp : ptsTo ptr .full c.data.toList = (ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1) := by
    conv => lhs; rw [hcat]
    rw [ptsTo_append (by omega), hc0]
  rw [hsp]
  refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1)
  exact pure_sepConj_intro_left ⟨hc0, hc1, hcat⟩ (by sep_perm)

theorem chunkOwn_of_parts (dst : BitVec 64) (c : Chunk) (c0 c1 : List (BitVec 8))
    (hdst : dst.toNat + 0x22 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 16)
    (hcat : c.data.toList = c0 ++ c1) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗
      ptsToU16 (dst + 32#64) .full c.index) ⊢ ChunkOwn dst .full c := by
  unfold ChunkOwn
  have hsp : (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1) = ptsTo dst .full c.data.toList := by
    rw [hcat, ptsTo_append (by rw [hc0, hc1]; omega), hc0]
  refine pure_sepConj_intro_left hdst ?_; rw [← sepConj_assoc, hsp]; exact Entails.rfl

@[expose] def VecU8HeapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

@[expose] def VecU8HalfFrame (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let h := Dfrac.own Qp.full.div2
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr h (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) h bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) h (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr h bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

private theorem pull_pure_2 {A B : SepProp} {P : Prop} : (A ∗ ⌜P⌝ ∗ B) ⊢ ⌜P⌝ ∗ (A ∗ B) := by sep_perm
private theorem pull_pure_4 {A B C D : SepProp} {P : Prop} :
    (A ∗ B ∗ C ∗ ⌜P⌝ ∗ D) ⊢ ⌜P⌝ ∗ A ∗ B ∗ C ∗ D := by sep_perm
private theorem pull_pures_45 {A B C D E : SepProp} {P Q : Prop} :
    (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ (⌜Q⌝ ∗ E)) ⊢ ⌜P⌝ ∗ ⌜Q⌝ ∗ A ∗ B ∗ C ∗ D ∗ E := by sep_perm
private theorem pull_pair_cap {A1 A2 B1 B2 : SepProp} :
    ((A1 ∗ A2) ∗ B1 ∗ B2) ⊢ (A1 ∗ B1) ∗ A2 ∗ B2 := by sep_perm
private theorem pull_pair_ptr {A0 B1 A2 L1 B2 L2 R : SepProp} :
    (A0 ∗ (B1 ∗ L1 ∗ A2) ∗ B2 ∗ L2 ∗ R) ⊢ (B1 ∗ B2) ∗ A0 ∗ (L1 ∗ L2) ∗ A2 ∗ R := by sep_perm

private theorem dfrac_half_ne_full : Dfrac.own Qp.full.div2 ≠ Dfrac.full := by
  intro h; injection h with hq; have hv := congrArg Qp.val hq
  dsimp [Qp.full, Qp.div2] at hv; norm_num at hv

private theorem ofNat64_inj_lt63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at h; exact h

private theorem leBytes64_inj {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  have hx := Carbon.Pure.word64OfBytesLE_leBytes64 x
  rw [h] at hx; exact hx.symm.trans (Carbon.Pure.word64OfBytesLE_leBytes64 y)

theorem vecU8_half_split (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecU8HeapOwn block cap bufPtr bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.full.div2) bs ∗
      VecU8HalfFrame block hdrPtr cap bufPtr bs := by
  unfold VecU8HeapOwn RustVecU8Own VecU8HalfFrame
  simp only [dfrac_half_ne_full, ↓reduceIte, sepConj_emp]
  refine Entails.trans pull_pure_4 ?_; apply pure_sepConj_elim_left; rintro ⟨hle, hlt, hne, hbnd⟩
  rw [show ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) =
      (ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap) ∗
       ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap)) from ptsTo_halve hdrPtr Qp.full _,
    show ptsToU64 (hdrPtr + 8#64) .full bufPtr =
      (ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr ∗
       ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr) from ptsTo_halve (hdrPtr + 8#64) Qp.full _,
    show ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) =
      (ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length)) from
      ptsTo_halve (hdrPtr + 16#64) Qp.full _]
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 0))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl))
    sep_perm
  · simp only [hc0, ↓reduceIte]
    rw [show ptsTo bufPtr .full bs =
        (ptsTo bufPtr (.own Qp.full.div2) bs ∗ ptsTo bufPtr (.own Qp.full.div2) bs) from
        ptsTo_halve bufPtr Qp.full bs]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [hc0, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl))
    sep_perm

theorem vecU8_half_rejoin (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustVecU8Own block hdrPtr (.own Qp.full.div2) bs ∗
      VecU8HalfFrame block hdrPtr cap bufPtr bs) ⊢
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      VecU8HeapOwn block cap bufPtr bs := by
  unfold RustVecU8Own VecU8HalfFrame VecU8HeapOwn
  simp only [dfrac_half_ne_full, ↓reduceIte, sepConj_emp]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap'
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr'
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, _, hlt', _, _⟩
  refine Entails.trans pull_pure_2 ?_; apply pure_sepConj_elim_left; rintro ⟨_, hle, hlt, hne, hbnd⟩
  have hag_cap := extract_pers (ptsTo_agree (addr := hdrPtr)
    (dq1 := .own Qp.full.div2) (dq2 := .own Qp.full.div2)
    (bs1 := leBytes64 (BitVec.ofNat 64 cap')) (bs2 := leBytes64 (BitVec.ofNat 64 cap)) (by simp))
  refine Entails.trans (Entails.trans pull_pair_cap (sepConj_mono_left _ hag_cap)) ?_
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap_bs
  have hcap_eq := (ofNat64_inj_lt63 hlt' hlt (leBytes64_inj hcap_bs)).symm; subst hcap_eq
  have hag_ptr := extract_pers (ptsTo_agree (addr := hdrPtr + 8#64)
    (dq1 := .own Qp.full.div2) (dq2 := .own Qp.full.div2)
    (bs1 := leBytes64 bufPtr') (bs2 := leBytes64 bufPtr) (by simp))
  refine Entails.trans (Entails.trans pull_pair_ptr (sepConj_mono_left _ hag_ptr)) ?_
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hptr_bs
  have hptr_eq := (leBytes64_inj hptr_bs).symm; subst hptr_eq
  change ((ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr) ∗
      (ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap) ∗
       ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap)) ∗
      (ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length)) ∗ _) ⊢ _
  rw [show (ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap) ∗
        ptsToU64 hdrPtr (.own Qp.full.div2) (BitVec.ofNat 64 cap)) =
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) from (ptsTo_halve hdrPtr Qp.full _).symm,
      show (ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr ∗
        ptsToU64 (hdrPtr + 8#64) (.own Qp.full.div2) bufPtr) =
        ptsToU64 (hdrPtr + 8#64) .full bufPtr from (ptsTo_halve (hdrPtr + 8#64) Qp.full _).symm,
      show (ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (hdrPtr + 16#64) (.own Qp.full.div2) (BitVec.ofNat 64 bs.length)) =
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) from
        (ptsTo_halve (hdrPtr + 16#64) Qp.full _).symm]
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hle, hlt, hne, hbnd⟩ Entails.rfl))))
    sep_perm
  · simp only [hc0, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hle, hlt, hne, hbnd⟩ Entails.rfl))))
    rw [ptsTo_halve bufPtr Qp.full bs]; sep_perm

@[expose] def AuthHdrChunks (cap0 : Nat) (ptr0 : BitVec 64) (len0 : Nat)
    (cap1 : Nat) (ptr1 : BitVec 64) (len1 : Nat) :
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0,
   leBytes64 (BitVec.ofNat 64 len0) ++ leBytes64 (BitVec.ofNat 64 cap1),
   leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 len1))

@[expose] def AuthHeapOwn (block : BitVec 64 → Nat → SepProp) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) : SepProp :=
  VecU8HeapOwn block cap0 ptr0 auth.rootKey ∗ VecU8HeapOwn block cap1 ptr1 auth.macKey

theorem authenticatorOwn_to_chunks (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator) :
    AuthenticatorOwn block ptr .full auth ⊢
      ∃ₛ (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64),
        let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ a0.length = 16 ∧ a1.length = 16 ∧ a2.length = 16⌝ ∗
        ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
        AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 := by
  unfold AuthenticatorOwn SpqrByteVecOwn RustVecU8Own AuthHeapOwn VecU8HeapOwn AuthHdrChunks
  simp only [↓reduceIte]; apply pure_sepConj_elim_left; intro hbnd48
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptr0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle0, hlt0, hne0, hb0⟩
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro cap1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptr1
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle1, hlt1, hne1, hb1⟩
  have hp0 := ptsToU64_pair_eq_ptsTo16 ptr (BitVec.ofNat 64 cap0) ptr0
  have hp1 := ptsToU64_pair_eq_ptsTo16 (ptr + 16#64)
    (BitVec.ofNat 64 auth.rootKey.length) (BitVec.ofNat 64 cap1)
  have hp2 := ptsToU64_pair_eq_ptsTo16 (ptr + 32#64) ptr1 (BitVec.ofNat 64 auth.macKey.length)
  have hadd24 : ptr + 16#64 + 8#64 = ptr + 24#64 := by bv_omega
  have hadd32 : ptr + 24#64 + 8#64 = ptr + 32#64 := by bv_omega
  have hadd40 : ptr + 24#64 + 16#64 = ptr + 32#64 + 8#64 := by bv_omega
  rw [hadd24] at hp1; rw [hadd32, hadd40]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ ptr0)
  refine Entails.trans ?_ (sepExists_intro _ cap1)
  refine Entails.trans ?_ (sepExists_intro _ ptr1)
  rw [← hp0, ← hp1, ← hp2]
  refine pure_sepConj_intro_left ⟨hbnd48, by simp, by simp, by simp⟩ ?_
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono
      (pure_sepConj_intro_left ⟨hle0, hlt0, hne0, hb0⟩ Entails.rfl)
      (pure_sepConj_intro_left ⟨hle1, hlt1, hne1, hb1⟩ Entails.rfl)))))
  sep_perm

theorem authenticatorOwn_of_chunks (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (ptsTo dst .full a0 ∗ ptsTo (dst + 16#64) .full a1 ∗ ptsTo (dst + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ⊢ AuthenticatorOwn block dst .full auth := by
  dsimp only [AuthHdrChunks]
  rw [← ptsToU64_pair_eq_ptsTo16 dst, ← ptsToU64_pair_eq_ptsTo16 (dst + 16#64),
    ← ptsToU64_pair_eq_ptsTo16 (dst + 32#64)]
  have hadd24 : dst + 16#64 + 8#64 = dst + 24#64 := by bv_omega
  have hadd32 : dst + 24#64 + 8#64 = dst + 32#64 := by bv_omega
  have hadd40 : dst + 32#64 + 8#64 = dst + 24#64 + 16#64 := by bv_omega
  rw [hadd24, hadd40, ← hadd32]
  unfold AuthHeapOwn VecU8HeapOwn AuthenticatorOwn SpqrByteVecOwn RustVecU8Own
  simp only [↓reduceIte]
  refine Entails.trans pull_pures_45 ?_
  apply pure_sepConj_elim_left; rintro ⟨hle0, hlt0, hne0, hb0⟩
  apply pure_sepConj_elim_left; rintro ⟨hle1, hlt1, hne1, hb1⟩
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap0))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ptr0))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ cap1))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ ptr1))
  refine Entails.trans ?_ (sepConj_mono
    (pure_sepConj_intro_left ⟨by omega, hle0, hlt0, hne0, hb0⟩ Entails.rfl)
    (pure_sepConj_intro_left ⟨by bv_omega, hle1, hlt1, hne1, hb1⟩ Entails.rfl))
  sep_perm

theorem authenticatorOwn_half_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (hptr : ptr.toNat + 48 ≤ 2 ^ 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ⊢
      AuthenticatorOwn block ptr (.own Qp.full.div2) auth ∗
      (VecU8HalfFrame block ptr cap0 ptr0 auth.rootKey ∗
       VecU8HalfFrame block (ptr + 24#64) cap1 ptr1 auth.macKey) := by
  dsimp only [AuthHdrChunks, AuthHeapOwn]
  rw [← ptsToU64_pair_eq_ptsTo16 ptr, ← ptsToU64_pair_eq_ptsTo16 (ptr + 16#64),
    ← ptsToU64_pair_eq_ptsTo16 (ptr + 32#64)]
  have hadd24 : ptr + 16#64 + 8#64 = ptr + 24#64 := by bv_omega
  have hadd32 : ptr + 24#64 + 8#64 = ptr + 32#64 := by bv_omega
  have hadd40 : ptr + 32#64 + 8#64 = ptr + 24#64 + 16#64 := by bv_omega
  rw [hadd24, hadd40, ← hadd32]; unfold AuthenticatorOwn SpqrByteVecOwn
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (ptr + 8#64) .full ptr0 ∗
     ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
     VecU8HeapOwn block cap0 ptr0 auth.rootKey) ∗
    (ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 cap1) ∗
     ptsToU64 (ptr + 24#64 + 8#64) .full ptr1 ∗
     ptsToU64 (ptr + 24#64 + 16#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
     VecU8HeapOwn block cap1 ptr1 auth.macKey))
    (sepConj_mono (vecU8_half_split block ptr cap0 ptr0 auth.rootKey (by omega))
      (vecU8_half_split block (ptr + 24#64) cap1 ptr1 auth.macKey (by bv_omega)))) ?_
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hptr Entails.rfl))

theorem authenticatorOwn_half_rejoin (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (auth : Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) :
    let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 auth.rootKey.length cap1 ptr1 auth.macKey.length
    (AuthenticatorOwn block ptr (.own Qp.full.div2) auth ∗
      (VecU8HalfFrame block ptr cap0 ptr0 auth.rootKey ∗
       VecU8HalfFrame block (ptr + 24#64) cap1 ptr1 auth.macKey)) ⊢
      ptsTo ptr .full a0 ∗ ptsTo (ptr + 16#64) .full a1 ∗ ptsTo (ptr + 32#64) .full a2 ∗
      AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 := by
  dsimp only [AuthHdrChunks, AuthHeapOwn]; unfold AuthenticatorOwn SpqrByteVecOwn
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
    (RustVecU8Own block ptr (.own Qp.full.div2) auth.rootKey ∗
     VecU8HalfFrame block ptr cap0 ptr0 auth.rootKey) ∗
    (RustVecU8Own block (ptr + 24#64) (.own Qp.full.div2) auth.macKey ∗
     VecU8HalfFrame block (ptr + 24#64) cap1 ptr1 auth.macKey))
    (sepConj_mono (vecU8_half_rejoin block ptr cap0 ptr0 auth.rootKey)
      (vecU8_half_rejoin block (ptr + 24#64) cap1 ptr1 auth.macKey))) ?_
  have hadd24 : ptr + 16#64 + 8#64 = ptr + 24#64 := by bv_omega
  have hadd32 : ptr + 24#64 + 8#64 = ptr + 32#64 := by bv_omega
  have hadd40 : ptr + 24#64 + 16#64 = ptr + 32#64 + 8#64 := by bv_omega
  rw [hadd32, hadd40, ← hadd24,
    ← ptsToU64_pair_eq_ptsTo16 ptr, ← ptsToU64_pair_eq_ptsTo16 (ptr + 16#64),
    ← ptsToU64_pair_eq_ptsTo16 (ptr + 32#64)]
  sep_perm

/-! ## 4. Pure `States` & `HeaderReceived` `rootKey.length ≤ stateBs.length` Helpers -/

theorem drop_min_eq_drop (tape : List (BitVec 8)) (k : Nat) :
    tape.drop (min tape.length k) = tape.drop k := by
  by_cases h : tape.length ≤ k
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (by omega)]

theorem macHdr_length_eq_32 {F : ShaCompress} {auth : Authenticator} {ep : Epoch}
    {hdr mac : Bytes} (h : auth.macHdr F ep hdr = .ok mac) : mac.length = 32 := by
  unfold Authenticator.macHdr at h; dsimp only at h
  split at h
  · injection h with heq; subst heq; simp
  · cases h

theorem spqrHkdfWith_length_32 (F : ShaCompress) (salt ikm info : Bytes) :
    (spqrHkdfWith F salt ikm info 32).length = 32 := by
  change (CryptoGames.HKDF.hkdfExpand F _ info 32).length = 32
  unfold CryptoGames.HKDF.hkdfExpand
  have hblk : (CryptoGames.HKDF.hkdfBlocks F
      (CryptoGames.HMAC.hmacWith F salt ikm) info ((32 + 31) / 32)).flatten.length = 32 := by
    simpa using CryptoVerification.LibsignalSpqrV1.length_flatten_hkdfBlocks F
      (CryptoGames.HMAC.hmacWith F salt ikm) info 1
  simp [List.length_take, hblk]

private theorem except_map_eq_ok {E α β : Type} {f : α → β} {e : Except E α} {y : β}
    (h : (f <$> e) = .ok y) : ∃ x, e = .ok x ∧ f x = y := by
  cases e with
  | error _ => cases h
  | ok x => injection h with hxy; exact ⟨x, rfl, hxy⟩

private theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {y : β}
    (h : Bind.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem from_pb_headerReceived_inv {F : ShaCompress} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s)) :
    ∃ pbHr u a dec, v1Pb.innerState = some (.headerReceived pbHr) ∧
      pbHr.uc = some u ∧ u.hdr.length = 64 ∧ u.auth = some a ∧
      s = { uc := { epoch := u.epoch, auth := (spqrAuthApi F).from_pb a, hdr := u.hdr },
            receiving_ek := dec } := by
  unfold States.from_pb at hfpb
  cases his : v1Pb.innerState with
  | none => rw [his] at hfpb; cases hfpb
  | some inner =>
    rw [his] at hfpb
    rcases inner with _ | _ | _ | _ | _ | _ | pbHr | _ | _ | _ | _ <;>
      try (obtain ⟨_, _, hbad⟩ := except_map_eq_ok hfpb; cases hbad)
    obtain ⟨s', hch, hs_inj⟩ := except_map_eq_ok hfpb
    injection hs_inj with hs'; subst hs'
    unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb at hch
    cases huc_opt : pbHr.uc with
    | none =>
      cases hrek : pbHr.receivingEk with
      | none =>
        rw [hrek, huc_opt] at hch
        dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hch
        cases hch
      | some d =>
        rw [hrek, huc_opt] at hch
        by_cases hpts : (d.ptsNeeded.toNat != CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE / 2) = true
        · simp only [hpts, ↓reduceIte, Bind.bind, Except.bind] at hch
          cases hch
        · simp only [hpts, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hch
          cases hch
    | some u =>
      have hch1 : ((do
          let uc ← CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb (spqrAuthApi F) u
          let receivingEk ← CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode spqrPolyApi pbHr.receivingEk
          .ok { uc := uc, receiving_ek := receivingEk }) :
          Except CryptoVerification.LibsignalSpqrV1.StatesError
            (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))) = .ok s' := by
        cases hrek : pbHr.receivingEk with
        | none =>
          rw [hrek, huc_opt] at hch
          simpa only [Bind.bind, Except.bind] using hch
        | some d =>
          rw [hrek, huc_opt] at hch
          by_cases hpts : (d.ptsNeeded.toNat != CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE / 2) = true
          · simp only [hpts, ↓reduceIte, Bind.bind, Except.bind] at hch
            cases hch
          · simpa only [hpts, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] using hch
      obtain ⟨uc, huc, hch2⟩ := except_bind_eq_ok hch1
      obtain ⟨dec, _hd, hs_eq⟩ := except_bind_eq_ok hch2
      change Except.ok _ = Except.ok _ at hs_eq
      injection hs_eq with hs_eq; subst hs_eq
      unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb at huc
      split at huc
      · rename_i hlen
        cases ha : u.auth with
        | none => rw [ha] at huc; cases huc
        | some a =>
          rw [ha] at huc; injection huc with huc'; subst huc'
          exact ⟨pbHr, u, a, dec, rfl, huc_opt, beq_iff_eq.mp hlen, ha, rfl⟩
      · cases huc
theorem headerReceived_hdr_length {F : ShaCompress} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s)) :
    s.uc.hdr.length = 64 := by
  obtain ⟨_, _, _, _, _, _, hlen, _, rfl⟩ := from_pb_headerReceived_inv hfpb; exact hlen
private def rkAuth (a : ProtoAuthenticator) : Nat := a.rootKey.length
private def rkUcHr (m : V1State.Unchunked.HeaderReceived) : Nat := optRaw rkAuth m.auth
private def rkChHr (m : V1State.Chunked.HeaderReceived) : Nat := optRaw rkUcHr m.uc
private def rkInner : V1State.InnerState → Nat | .headerReceived v => rkChHr v | _ => 0
private def rkV1 (m : V1State) : Nat := optRaw rkInner m.innerState
private def rkPqInner : PqRatchetState.Inner → Nat | .v1 v => rkV1 v
private def rkPqState (m : PqRatchetState) : Nat := optRaw rkPqInner m.inner
@[simp, reducible] private def unOk {S : Type} (s : S) : Except DecodeErr (S × Bytes) → S
  | .ok (s', _) => s' | .error _ => s
private theorem branch_ite {R : Prop} {c : Bool} [Decidable (c = true)] {α : Type}
    {a b : Except DecodeErr α} {x : α} (h : (if c then a else b) = .ok x)
    (ha : a = .ok x → R) (hb : b = .ok x → R) : R := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; exact ha h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact hb h
private theorem bind_pair_ok {S α : Type} {e : Except DecodeErr (α × Bytes)}
    {k : α × Bytes → Except DecodeErr (S × Bytes)} (s : S) {s' : S} {rest' : Bytes}
    (h : Bind.bind e k = .ok (s', rest'))
    (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    ∃ v, e = .ok (v, rest') ∧ s' = unOk s (k (v, rest')) := by
  rcases he : e with _ | ⟨v, bs'⟩
  · simp [he, Bind.bind, Except.bind] at h
  · rw [he] at h; change k (v, bs') = .ok (s', rest') at h
    rw [hk v bs'] at h; injection h with hp; injection hp with hs hr; subst hr
    exact ⟨v, rfl, hs.symm⟩

private theorem mergeBytes_len_le {wt : WireType} {rest v rest' : Bytes}
    (h : mergeBytes wt rest = .ok (v, rest')) :
    rest'.length ≤ rest.length ∧ v.length ≤ rest.length - rest'.length := by
  unfold mergeBytes checkWireType at h; split at h
  · nomatch h
  · simp only [Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint rest with _ | ⟨len, r0⟩
    · simp [hdv] at h
    · have hlt : r0.length < rest.length := decodeVarint_length_lt hdv
      simp only [hdv, takeExact_eq_take_drop] at h; split at h
      · rename_i hle; injection h with hp; injection hp with hv hr; subst hv hr
        simp only [List.length_take_of_le hle, List.length_drop]; omega
      · nomatch h

private theorem skip_bound1 {S : Type} {rk : S → Nat} {m m' : S} {wt : WireType}
    {tag : BitVec 32} {rest rest' : Bytes} {depth : Nat}
    (h : Bind.bind (skipField wt tag rest depth) (fun bs' => Except.ok (m, bs')) = .ok (m', rest')) :
    rest'.length ≤ rest.length ∧ rk m' ≤ rk m + 1 * (rest.length - rest'.length + 1) := by
  rcases hs : skipField wt tag rest depth with _ | bs'
  · simp [hs, Bind.bind, Except.bind] at h
  · simp only [hs, Bind.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨skipField_length_le hs, by omega⟩

private theorem msg_zero_bound1 {Sub S : Type}
    {mf : Sub → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (Sub × Bytes)}
    {raw : Sub → Nat} {K : Nat} (hb : MergeFieldBound mf raw K) {rk : S → Nat}
    {wt : WireType} {prev : Sub} {rest rest' : Bytes} {depth : Nat}
    {k : Sub × Bytes → Except DecodeErr (S × Bytes)} (m : S) {m' : S}
    (h : Bind.bind (mergeMessage mf wt prev rest depth) k = .ok (m', rest'))
    (hz : ∀ v, rk (unOk m (k (v, rest'))) = 0 := by intro _; rfl)
    (hk : ∀ v bs', k (v, bs') = .ok (unOk m (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rk m' ≤ rk m + 1 * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok m h hk
  exact ⟨(mergeMessage_raw_le hb he).1, by rw [hz v]; omega⟩

private theorem mfb_rkAuth : MergeFieldBound ProtoAuthenticator.mergeField rkAuth 1 := by
  intro m tag wt rest depth m' rest' h; unfold ProtoAuthenticator.mergeField at h
  refine branch_ite h (fun h => ?_) (fun h => branch_ite h (fun h => ?_) (fun h => skip_bound1 h))
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; obtain ⟨hle, hv⟩ := mergeBytes_len_le he
    exact ⟨hle, by dsimp [rkAuth]; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; exact ⟨(mergeBytes_len_le he).1, by dsimp [rkAuth]; omega⟩

private theorem mfb_rkUcHr : MergeFieldBound V1State.Unchunked.HeaderReceived.mergeField rkUcHr 1 := by
  intro m tag wt rest depth m' rest' h; unfold V1State.Unchunked.HeaderReceived.mergeField at h
  refine branch_ite h (fun h => ?_) (fun h => branch_ite h (fun h => ?_)
    (fun h => branch_ite h (fun h => ?_) (fun h => skip_bound1 h)))
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
    exact ⟨(protoPrefixStep_mergeUint64 wt).length_le he, by dsimp [rkUcHr]; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; obtain ⟨hle, hv⟩ := mergeOptMessage_raw_le mfb_rkAuth rfl he
    exact ⟨hle, by dsimp [rkUcHr] at hv ⊢; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; exact ⟨(mergeBytes_len_le he).1, by dsimp [rkUcHr]; omega⟩

private theorem mfb_polyDec0 :
    MergeFieldBound CryptoVerification.LibsignalSpqrV1.PolynomialDecoder.mergeField (fun _ => 0) 0 :=
  fun m tag wt rest depth m' rest' h =>
    ⟨(mergeFieldBound_polyDec m tag wt rest depth m' rest' h).1, by dsimp only; omega⟩

private theorem mfb_rkChHr : MergeFieldBound V1State.Chunked.HeaderReceived.mergeField rkChHr 1 := by
  intro m tag wt rest depth m' rest' h; unfold V1State.Chunked.HeaderReceived.mergeField at h
  refine branch_ite h (fun h => ?_) (fun h => branch_ite h (fun h => ?_) (fun h => skip_bound1 h))
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; obtain ⟨hle, hv⟩ := mergeOptMessage_raw_le mfb_rkUcHr rfl he
    exact ⟨hle, by dsimp [rkChHr] at hv ⊢; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
    exact ⟨(mergeOptMessage_raw_le mfb_polyDec0 rfl he).1, by dsimp [rkChHr]; omega⟩

private theorem rkChHr_prev_le (m : Option V1State.InnerState) :
    rkChHr (match m with | some (.headerReceived v) => v | _ => default) ≤ optRaw rkInner m := by
  cases m with | none => exact Nat.le_refl _ | some im => cases im <;> exact Nat.le_refl _

private theorem rkV1_prev_le (m : Option PqRatchetState.Inner) :
    rkV1 (match m with | some (.v1 v) => v | none => default) ≤ optRaw rkPqInner m := by
  cases m with | none => exact Nat.zero_le _ | some im => cases im; exact Nat.le_refl _

private theorem mfb_rkInner : MergeFieldBound V1State.InnerState.merge (optRaw rkInner) 1 := by
  intro m tag wt rest depth m' rest' h; unfold V1State.InnerState.merge at h
  refine branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chKeysUnsampled m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chKeysSampled m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chHeaderSent m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chCt1Received m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chEkSentCt1Received m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chNoHeaderReceived m h) fun h =>
    branch_ite h (fun h => ?_) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chCt1Sampled m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chEkReceivedCt1Sampled m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chCt1Acknowledged m h) fun h =>
    branch_ite h (fun h => msg_zero_bound1 mergeFieldBound_chCt2Sampled m h) fun h =>
    skip_bound1 h
  dsimp only at h
  obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
  obtain ⟨hle, hv⟩ := mergeMessage_raw_le mfb_rkChHr he
  have hv' : rkChHr v ≤ optRaw rkInner m + 1 * (rest.length - rest'.length) :=
    Nat.le_trans hv (Nat.add_le_add_right (rkChHr_prev_le m) _)
  refine ⟨hle, ?_⟩; change rkChHr v ≤ optRaw rkInner m + 1 * (rest.length - rest'.length + 1); omega

private theorem mfb_rkV1 : MergeFieldBound V1State.mergeField rkV1 1 := by
  intro m tag wt rest depth m' rest' h; unfold V1State.mergeField at h
  refine branch_ite h (fun h => ?_) (fun h => skip_bound1 h)
  obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; exact mfb_rkInner m.innerState tag wt rest depth v rest' he

private theorem mfb_rkPqInner : MergeFieldBound PqRatchetState.Inner.merge (optRaw rkPqInner) 1 := by
  intro m tag wt rest depth m' rest' h; unfold PqRatchetState.Inner.merge at h
  refine branch_ite h (fun h => ?_) (fun h => skip_bound1 h)
  dsimp only at h
  obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
  obtain ⟨hle, hv⟩ := mergeMessage_raw_le mfb_rkV1 he
  have hv' : rkV1 v ≤ optRaw rkPqInner m + 1 * (rest.length - rest'.length) :=
    Nat.le_trans hv (Nat.add_le_add_right (rkV1_prev_le m) _)
  refine ⟨hle, ?_⟩; change rkV1 v ≤ optRaw rkPqInner m + 1 * (rest.length - rest'.length + 1); omega

private theorem mfb_rkPqState : MergeFieldBound PqRatchetState.mergeField rkPqState 1 := by
  intro m tag wt rest depth m' rest' h; unfold PqRatchetState.mergeField at h
  refine branch_ite h (fun h => ?_) (fun h => branch_ite h (fun h => ?_)
    (fun h => branch_ite h (fun h => ?_) (fun h => skip_bound1 h)))
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
    exact ⟨(mergeOptMessage_raw_le mergeFieldBound_vn rfl he).1, by dsimp [rkPqState]; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h
    exact ⟨(mergeOptMessage_raw_le mergeFieldBound_chain rfl he).1, by dsimp [rkPqState]; omega⟩
  · obtain ⟨v, he, rfl⟩ := bind_pair_ok m h; exact mfb_rkPqInner m.inner tag wt rest depth v rest' he

theorem headerReceived_rootKey_le_stateBs {F : ShaCompress} {stateBs : Bytes}
    {stPb : PqRatchetState} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s)) :
    s.uc.auth.rootKey.length ≤ stateBs.length := by
  have hrk_st : rkPqState stPb ≤ stateBs.length := by
    unfold spqrDecodeState CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState at hdec
    split at hdec
    · injection hdec with h; subst h; simp [rkPqState]
    · cases hd : PqRatchetState.decode stateBs with
      | error _ => simp [hd] at hdec
      | ok st' =>
        simp only [hd, Except.ok.injEq] at hdec; subst st'
        have hloop := mergeFieldsLoop_raw_le mfb_rkPqState stateBs.length default stateBs
          RECURSION_LIMIT stPb hd
        have h0 : rkPqState default = 0 := rfl
        omega
  obtain ⟨pbHr, u, a, _, his, huc, _, ha, rfl⟩ := from_pb_headerReceived_inv hfpb
  have heq : rkPqState stPb = a.rootKey.length := by
    simp [rkPqState, hinner, rkPqInner, rkV1, his, rkInner, rkChHr, huc, rkUcHr, ha, rkAuth]
  change a.rootKey.length ≤ stateBs.length
  rw [← heq]; exact hrk_st

theorem headerReceived_rootKey_add32_le_max {F : ShaCompress} {stateBs : Bytes}
    {stPb : PqRatchetState} {v1Pb : V1State}
    {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    (hstate_len : stateBs.length < 2 ^ 30) (hdec : spqrDecodeState stateBs = .ok stPb)
    (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s)) :
    s.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ := by
  have hle := headerReceived_rootKey_le_stateBs hdec hinner hfpb; dsimp [MAX_MALLOC_REQ]; omega

end LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
