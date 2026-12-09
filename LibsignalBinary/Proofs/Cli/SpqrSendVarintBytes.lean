/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.CliSpqrRatchetBytesEncRepDecomp
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes

/-!
# SPQR Pre-Reserved `prost::encoding::bytes::encode_repeated` (`Cli.SpqrSendVarintBytes`)

Delegates shared arithmetic/slice/ownership helpers to `LibsignalBinary.Proofs.Spqr.ProtoVarintBytes`
and proves the `0-sorry` pre-reserved `AbiCallOk` contract `ratchet_bytes_encode_repeated_cap_atom_ok`
(`prostBytesEncodeRepeatedCapSpec`) for `ratchetBytesEncodeRepeatedAtom` (`59i`) via `ProofLib.VDec.V2`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit Reaches regsOwn
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig AtomVeneersLoaded atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_c
)
open VDec.Lift (FrameLayout)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeBytesUncond encodeRepeatedBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx ratchetEncodeVarintAtom ratchetBytesEncodeRepeatedAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at ptsTo_append_at encodeVarint_len_pos
  ratchet_encode_varint_cap_code_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (latch_sub24_eq next_slice_bound)
open GeneratedLean.VDec.CliSpqrRatchetBytesEncRepDecomp (
  cliSpqrRatchetBytesEncRepMachCFG cliSpqrRatchetBytesEncRepHints
  cliSpqrRatchetBytesEncRepIR cliSpqrRatchetBytesEncRep_decompiled
)

/-! ## 1. `AbiSpec` Contract, `memcpy` Extraction, & Delegated Pure/Ownership Helpers -/

/-- Pre-reserved `bytes::encode_repeated(tag @ w0, slicePtr @ x1, sliceLen @ x2, vecPtr @ x3)`. -/
@[expose] def prostBytesEncodeRepeatedCapSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 vss.length ∧
      rb.x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
      bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
    SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecSliceOwn block slicePtr dq vss ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss)

#derive_abi_frames prostBytesEncodeRepeatedCapSpec

private def prostBytesEncodeRepeatedCapCallSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) : CallSpec :=
  .fn4 (stackNeed := 128)
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0.truncate 32 = tag ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 vss.length ∧
        x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
        bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
      SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ _ _ =>
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss))

theorem ctx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx CoinsCodeCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_eq_zero_iff hn

theorem bv64_ofNat_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n != 0#64) = true ↔ 1 ≤ n :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_ne_zero_iff hn

theorem key_orr_eq {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.key_orr_eq htag

theorem bv64_sub_lt_iff {used cap vlen : Nat} (hle : used ≤ cap) (hcap63 : cap < 2 ^ 63) (hv63 : vlen < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 vlen) ↔ cap < used + vlen :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_sub_lt_iff hle hcap63 hv63

theorem bv64_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_add_ofNat a b

theorem reaches_perm_after_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : A ∗ B ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.reaches_perm_after_2 hk hperm

/-- Tail of a `SpqrByteVecOwn` element (opaque to `sym_steps` so `if` is not expanded). -/
@[expose] def VecElemTail (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if vCap = 0 then emp
  else ptsTo vPtr dq v ∗
    (if dq = .full then ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap else emp)

/-- Extra ownership tail after `ptsTo vPtr dq v` inside `VecElemTail`. -/
@[expose] def VecElemExtra (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if dq = .full then ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap else emp

theorem unpack_vec_elem (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) :
    SpqrByteVecOwn block p dq v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧ vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ VecElemTail block vPtr dq vCap v) := rfl

theorem vecElemTail_pos (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) (hpos : 1 ≤ vCap) :
    VecElemTail block vPtr dq vCap v = (ptsTo vPtr dq v ∗ VecElemExtra block vPtr dq vCap v) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.vecElemTail_pos block vPtr dq vCap v hpos

theorem pack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ VecElemTail block vPtr dq vCap v) ⊢
    SpqrByteVecOwn block p dq v :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_vec_elem block p vPtr dq vCap v hp24 hv_le hv63 hvNe hvBd

theorem pack_byteVecCapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (fullBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : fullBs.length ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      ptsTo bufPtr .full fullBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length)) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap fullBs :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_byteVecCapOwn vecPtr bufPtr cap fullBs hpos hvec24 hlen h63 hne hbd

/-! ## 2. Pre-Reserved `bytes::encode_repeated` via `ProofLib.VDec.V2` -/

private theorem unpack_byteVecCapOwn_pos (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hpos : 1 ≤ cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) := by
  have hc0 : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn; simp only [hc0, ↓reduceIte]; exact Entails.rfl

private theorem enc_rep_ir_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (vecPtr bufPtr curSlicePtr : BitVec 64) (dq : Dfrac)
    (vs : List (List (BitVec 8))) (v curBs : List (BitVec 8)) (cap : Nat)
    (post tailPost : List VDec.IR.Val → SepProp) (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap) :
    let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
    (ctx ∗ SpqrByteVecOwn block curSlicePtr dq v ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
      (∀ₛ retVal : BitVec 64,
        (SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrRatchetBytesEncRepMachCFG cliSpqrRatchetBytesEncRepHints 48)
          cliSpqrRatchetBytesEncRepIR ab post 3
          [.i64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .i64 (curSlicePtr + 16#64),
           .i64 keyVal, .i64 vecPtr, .i64 retVal] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrRatchetBytesEncRepMachCFG cliSpqrRatchetBytesEncRepHints 48)
      cliSpqrRatchetBytesEncRepIR ab post 4
      [.i64 (curSlicePtr + 16#64), .i64 keyVal, .i64 vecPtr,
       .i64 (BitVec.ofNat 64 (24 * (v :: vs).length))] tailPost := by
  intro keyVal
  have hvarint : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hfit_split : curBs.length + (encodeKey tag .lengthDelimited).length +
      (encodeVarint (BitVec.ofNat 64 v.length)).length + v.length ≤ cap := by
    simpa [encodeBytesUncond, List.length_append, Nat.add_assoc] using hfit_elem
  have h8 : BitVec.ofNat 64 (16 + 18446744073709551608) = 8#64 := by decide
  iStart as [#hctx [hvec [hcapOwn hk]]]
  rw [unpack_vec_elem]
  iDestruct hvec as ⟨%vCap, %vPtr, [%hv [hvCap [hvPtr [hvLen hvTail]]]]⟩
  rcases hv with ⟨hv24, hv_le, hv63, hvNe, hvBd⟩
  dsimp only [ptsToU64]
  wp_steps
  rw [h8, show curSlicePtr + 16#64 = (curSlicePtr + 8#64) + 8#64 by bv_omega]
  wp_steps
  rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl]
  have haddr_vi : pl.atomAddr ratchetEncodeVarintAtom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64 := by
    rw [BitVec.add_zero]; rfl
  -- Call 1: encode_varint(keyVal, vecPtr)
  have hvi1_fn := fnSpecAt_of_abiCallOk_c 2 1
    (ratchet_encode_varint_cap_code_ok (onExit := onExit) keyVal vecPtr bufPtr cap curBs hvarint)
  rw [haddr_vi] at hvi1_fn
  iDestruct (hvi1_fn) with [#hctx] as #hvi1
  wp_call
  dsimp only [CallSpec.ofAbiSpec, prostEncodeVarintCapSpec, CallSig.c, CallSig.regsOfVals,
    AtomSep.ABI.V2.RegLoc.gprs, AtomSep.ABI.V2.RegLoc.write, List.take, List.map, List.finRange,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcapOwn]
  · iFrame!; change curBs.length + (encodeKey tag .lengthDelimited).length ≤ cap; omega
  · iIntros %_r1 hcapOwn; iClear hvi1
    wp_steps
    -- Call 2: encode_varint(v.length, vecPtr)
    have hvi2_fn := fnSpecAt_of_abiCallOk_c 2 1
      (ratchet_encode_varint_cap_code_ok (onExit := onExit) (BitVec.ofNat 64 v.length) vecPtr bufPtr cap
        (curBs ++ encodeVarint keyVal) hvarint)
    rw [haddr_vi] at hvi2_fn
    iDestruct (hvi2_fn) with [#hctx] as #hvi2
    wp_call
    dsimp only [CallSpec.ofAbiSpec, prostEncodeVarintCapSpec, CallSig.c, CallSig.regsOfVals,
      AtomSep.ABI.V2.RegLoc.gprs, AtomSep.ABI.V2.RegLoc.write, List.take, List.map, List.finRange,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcapOwn]
    · iFrame!
      change curBs.length + (encodeKey tag .lengthDelimited).length + (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ cap
      omega
    · iIntros %r2 hcapOwn; iClear hvi2
      generalize hmid_def : (curBs ++ encodeVarint keyVal) ++ encodeVarint (BitVec.ofNat 64 v.length) = midBs
      have hmid_len : midBs.length = curBs.length + (encodeKey tag .lengthDelimited).length +
          (encodeVarint (BitVec.ofNat 64 v.length)).length := by
        rw [← hmid_def]
        show ((curBs ++ encodeKey tag .lengthDelimited) ++ encodeVarint (BitVec.ofNat 64 v.length)).length =
          curBs.length + (encodeKey tag .lengthDelimited).length + (encodeVarint (BitVec.ofNat 64 v.length)).length
        simp [List.length_append, Nat.add_assoc]
      have hnext_eq : midBs ++ v = curBs ++ encodeBytesUncond tag v := by
        rw [← hmid_def]
        show ((curBs ++ encodeKey tag .lengthDelimited) ++ encodeVarint (BitVec.ofNat 64 v.length)) ++ v =
          curBs ++ encodeBytesUncond tag v
        simp [encodeBytesUncond, List.append_assoc]
      have hpos_cap : 1 ≤ cap := by have := encodeVarint_len_pos (BitVec.ofNat 64 v.length); omega
      iDestruct (unpack_byteVecCapOwn_pos vecPtr bufPtr cap midBs hpos_cap) with [hcapOwn] as
        [%hmb [hmCap [hmPtr [hmLen [hmBs hmUn]]]]]
      rcases hmb with ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hhi
      · exfalso
        rw [AtomSep.conditionHolds_HI_subPState] at hhi
        have hlt : cap < midBs.length + v.length :=
          (bv64_sub_lt_iff hmid_le hcap63 (by omega : v.length < 2 ^ 63)).mp
            (of_decide_eq_true hhi)
        omega
      · wp_steps; wp_branch hnz
        · have hv_pos : 1 ≤ v.length := (bv64_ofNat_ne_zero_iff (by omega : v.length < 2 ^ 64)).mp hnz
          rw [vecElemTail_pos block vPtr dq vCap v (by omega)]
          iDestruct hvTail as [hvBs hvExtra]
          rw [uninit_split_at bufPtr midBs.length v.length cap (by omega) hbufBd]
          iDestruct hmUn as [hmDst hmRem]
          wp_steps
          have hvn : (BitVec.ofNat 64 v.length).toNat = v.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.length < 2 ^ 64)]
          have hadd : (bufPtr + BitVec.ofNat 64 midBs.length).toNat = bufPtr.toNat + midBs.length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : midBs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midBs.length < 2 ^ 64)]
          iDestruct (fnSpecAt_of_abiCallOk_c 3 1 (ctx_memcpy_uninit_ok (onExit := onExit) dq v hpl hctx)) with [#hctx] as #hmc
          wp_call
          dsimp only [CallSpec.ofAbiSpec, memcpyUninitSpec, CallSig.c, AtomSep.ABI.V2.RegLoc.gprs]
          rw [show List.take 3 (List.finRange 8) = [0, 1, 2] by decide,
              show List.take 1 (List.finRange 8) = [0] by decide]
          dsimp only [CallSig.regsOfVals, List.map, List.foldl, AtomSep.ABI.V2.RegLoc.write,
            AtomSep.ABI.V2.writeGpr8, AtomSep.ABI.V2.AbiVal.as64]
          rw [hvn]
          iSplitL [hmDst hvBs]
          · iFrame!
          · iIntros %rm hmcPost; iClear hmc
            iDestruct hmcPost as [hmCopied [hvBs %_hmp]]
            wp_steps; wp_jump
            have hml : (curBs ++ encodeBytesUncond tag v).length = midBs.length + v.length := by
              rw [← hnext_eq, List.length_append]
            iCombine hmBs hmCopied as hmApp
            rw [ptsTo_append_at bufPtr midBs v (by omega), hnext_eq, bv64_add_ofNat, ← hml]
            iCombine hvBs hvExtra as hvTail'
            rw [← vecElemTail_pos block vPtr dq vCap v (by omega)]
            iDestruct (pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
              hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd)
              with [hmCap hmPtr hmLen hmApp hmRem] as hcap'
            iSpecialize hk with rm
            iApply hk; iFrame!
            iExists vCap; iExists vPtr; iFrame!
        · have hv0 : v.length = 0 := (bv64_ofNat_eq_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
          have hm_eq : midBs = curBs ++ encodeBytesUncond tag v := by
            simpa [List.eq_nil_of_length_eq_zero hv0] using hnext_eq
          wp_steps; wp_jump
          rw [hm_eq] at hmid_le; rw [hm_eq]
          iDestruct (pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
            hpos_cap hvec24 hmid_le hcap63 hbufNe hbufBd)
            with [hmCap hmPtr hmLen hmBs hmUn] as hcap'
          iSpecialize hk with r2
          iApply hk; iFrame!
          iExists vCap; iExists vPtr; iFrame!

private theorem enc_rep_ir_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (curSlicePtr : BitVec 64) (curBs : List (BitVec 8)),
      curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap →
      (ctx ∗ SpqrByteVecOwn block curSlicePtr dq v ∗
        SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
        (∀ₛ rv : BitVec 64,
          (SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeRepeatedBytes tag (v :: vs))) -∗
          post [.i64 rv])) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrRatchetBytesEncRepMachCFG cliSpqrRatchetBytesEncRepHints 48)
        cliSpqrRatchetBytesEncRepIR ab post 4
        [.i64 (curSlicePtr + 16#64), .i64 keyVal, .i64 vecPtr,
         .i64 (BitVec.ofNat 64 (24 * (v :: vs).length))] tailPost := by
  intro keyVal vs
  induction vs with
  | nil =>
    intro v curSlicePtr curBs _ hfit
    iStart as [#hctx [hv [hsl [hcapOwn hk]]]]
    iApply (enc_rep_ir_iter block tag vecPtr bufPtr curSlicePtr dq [] v curBs cap post tailPost ab
      hpl hctx (by simpa [encodeRepeatedBytes] using hfit))
    iFrame!
    iIntros %rv [hv' hcap']
    wp_steps; wp_branch heq24
    · wp_steps; wp_jump; wp_steps; wp_ret_raw
      simp only [encodeRepeatedBytes, List.foldr_cons, List.foldr_nil, List.append_nil]
      iSpecialize hk with rv
      iApply hk; iFrame!
      dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; iFrame!
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq24; simp at heq24
  | cons vNext vsRest ih =>
    intro v curSlicePtr curBs hslice_bd hfit
    have hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap := by
      simp only [encodeRepeatedBytes, List.foldr_cons, List.length_append] at hfit; omega
    have hm_bd : 24 * ((vNext :: vsRest).length + 1) ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hslice_bd ⊢; omega
    iStart as [#hctx [hv [hsl [hcapOwn hk]]]]
    iApply (enc_rep_ir_iter block tag vecPtr bufPtr curSlicePtr dq (vNext :: vsRest) v curBs cap
      post tailPost ab hpl hctx hfit_elem)
    iFrame!
    iIntros %rv [hv' hcap']
    wp_steps; wp_branch heq24
    · exfalso
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq24
      have h24 : BitVec.ofNat 64 (24 * ((vNext :: vsRest).length + 1)) = 24#64 := by
        simpa [List.length_cons] using heq24
      have hnat := congrArg BitVec.toNat h24
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      change 24 * ((vNext :: vsRest).length + 1) = 24 at hnat
      simp only [List.length_cons] at hnat; omega
    · rw [show BitVec.ofNat 64 (24 * (v :: vNext :: vsRest).length) - 24#64 =
            BitVec.ofNat 64 (24 * (vNext :: vsRest).length) from latch_sub24_eq hm_bd,
          show curSlicePtr + BitVec.ofNat 64 (16 + 24) = (curSlicePtr + 24#64) + 16#64 by bv_omega]
      dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
      iDestruct hsl as [hvNext hslRest]
      iApply (ih vNext (curSlicePtr + 24#64) (curBs ++ encodeBytesUncond tag v)
        (next_slice_bound (by simp) hslice_bd)
        (by simpa [encodeRepeatedBytes, List.length_append, Nat.add_assoc] using hfit))
      iFrame!
      iIntros %rv' [hsl' hcap'']
      simp only [encodeRepeatedBytes, List.foldr_cons, List.append_assoc]
      iSpecialize hk with rv'
      iApply hk; iFrame!
      dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; iFrame!

/-- Pre-reserved `prost::encoding::bytes::encode_repeated` (`ratchetBytesEncodeRepeatedAtom`, `59i`). -/
theorem ratchet_bytes_encode_repeated_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id) ctx
      (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetBytesEncodeRepeatedAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded ratchetBytesEncodeRepeatedAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers ratchetBytesEncodeRepeatedAtom.id))
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    ratchetBytesEncodeRepeatedAtom cliSpqrRatchetBytesEncRepMachCFG cliSpqrRatchetBytesEncRepHints
    cliSpqrRatchetBytesEncRepIR
    (prostBytesEncodeRepeatedCapCallSpec block tag slicePtr vecPtr bufPtr dq vss cap bs)
    48 hcode hven cliSpqrRatchetBytesEncRep_decompiled ?_
    (hstack := by dsimp only [prostBytesEncodeRepeatedCapCallSpec, CallSpec.fn4, CallSig.c, cliSpqrRatchetBytesEncRepHints])
    (hchkShape := by dsimp only [prostBytesEncodeRepeatedCapCallSpec, CallSpec.fn4, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [prostBytesEncodeRepeatedCapCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hp [hsl hcapOwn]]
  rcases hp with ⟨hx0, hx1, hx2, hx3, _, _, hslice_bd, hfit⟩
  subst a1 a2 a3
  cases vss with
  | nil =>
    wp_steps; wp_branch hcbz
    · wp_steps; wp_ret_raw
      simp only [encodeRepeatedBytes, List.foldr_nil, List.append_nil]; iFrame!
    · exfalso; simp at hcbz
  | cons v0 vsRest =>
    wp_steps; wp_branch hcbz
    · exfalso
      have := (bv64_ofNat_eq_zero_iff (by omega : (v0 :: vsRest).length < 2 ^ 64)).mp (by simpa using hcbz)
      simp at this
    · wp_steps; wp_jump
      have hkey : BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 a0 <<< (3 % 32)) =
          ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
        rw [hx0]; change BitVec.zeroExtend 64 (2#32 ||| tag <<< 3) = BitVec.zeroExtend 64 (tag <<< 3 ||| 2#32)
        rw [BitVec.or_comm]
      have hstride : (BitVec.ofNat 64 (v0 :: vsRest).length + BitVec.ofNat 64 (v0 :: vsRest).length <<< 1) <<< 3 =
          BitVec.ofNat 64 (24 * (v0 :: vsRest).length) := by
        apply BitVec.eq_of_toNat_eq
        have hn : 24 * (v0 :: vsRest).length ≤ 2 ^ 64 := by omega
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length + (v0 :: vsRest).length * 2 < 2 ^ 64)]
        congr 1; omega
      rw [hkey, hstride]
      dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
      iDestruct hsl as [hv0 hslRest]
      iApply (enc_rep_ir_loop block tag vecPtr bufPtr dq cap allocaBase _ _ hpl hctx
        vsRest v0 slicePtr bs hslice_bd hfit)
      iFrame!
      iIntros %rv [hsl' hcap']
      dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
      iFrame!

end LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
