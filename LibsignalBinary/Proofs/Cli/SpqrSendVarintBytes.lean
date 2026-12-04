/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes

/-!
# SPQR Pre-Reserved `prost::encoding::bytes::encode_repeated` (`Cli.SpqrSendVarintBytes`)

Delegates shared arithmetic/slice/ownership helpers to `LibsignalBinary.Proofs.Spqr.ProtoVarintBytes`
and proves the `0-sorry` pre-reserved `AbiCallOk` contract `ratchet_bytes_encode_repeated_cap_atom_ok`
(`prostBytesEncodeRepeatedCapSpec`) for `ratchetBytesEncodeRepeatedAtom` (`59i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeBytesUncond encodeRepeatedBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
  ratchetEncodeVarintAtom ratchetBytesEncodeRepeatedAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  uninit_split_at ptsTo_append_at encodeVarint_len_pos ratchet_encode_varint_cap_code_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  stride24_calc_eq latch_sub24_eq latch_beq24_iff ptr_step24_eq next_slice_bound
  reaches_stack_bound EncRepSavedRegs encRepSavedRegs_step encRepSavedRegs_after_call
  EncRepStackFrame
)

/-! ## 1. `AbiSpec` Contract, `memcpy` Extraction, & Delegated Pure/Ownership Helpers -/

/-- Pre-reserved `bytes::encode_repeated(tag @ w0, slicePtr @ x1, sliceLen @ x2, vecPtr @ x3)`. -/
@[expose] def prostBytesEncodeRepeatedCapSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧
      rb.x2 = BitVec.ofNat 64 vss.length ∧ rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
      bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
    SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecSliceOwn block slicePtr dq vss ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss)

@[simp] theorem prostBytesEncodeRepeatedCapSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) :
    (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostBytesEncodeRepeatedCapSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) :
    (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ctx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx CoinsCodeCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

private theorem ctx_code_rep {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded ratchetBytesEncodeRepeatedAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem ctx_code_enc {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_eq_zero_iff hn

theorem bv64_ofNat_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n != 0#64) = true ↔ 1 ≤ n :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_ne_zero_iff hn

theorem key_orr_eq {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.key_orr_eq htag

theorem bv64_sub_lt_iff {used cap vlen : Nat}
    (hle : used ≤ cap) (hcap63 : cap < 2 ^ 63) (hv63 : vlen < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 vlen) ↔
      cap < used + vlen :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_sub_lt_iff hle hcap63 hv63

theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_add_ofNat a b

theorem reaches_perm_after_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post)
    (hperm : A ∗ B ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.reaches_perm_after_2 hk hperm

/-- Tail of a `SpqrByteVecOwn` element (opaque to `sym_steps` so `if` is not expanded). -/
@[expose] def VecElemTail (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if vCap = 0 then emp
  else ptsTo vPtr dq v ∗
    (if dq = .full then
      ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap
     else emp)

/-- Extra ownership tail after `ptsTo vPtr dq v` inside `VecElemTail`. -/
@[expose] def VecElemExtra (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if dq = .full then
    ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap
  else emp

theorem unpack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) :
    SpqrByteVecOwn block p dq v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
          vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (p + 8#64) dq vPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗
        VecElemTail block vPtr dq vCap v) := rfl

theorem vecElemTail_pos (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) (hpos : 1 ≤ vCap) :
    VecElemTail block vPtr dq vCap v =
      (ptsTo vPtr dq v ∗ VecElemExtra block vPtr dq vCap v) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.vecElemTail_pos block vPtr dq vCap v hpos

theorem pack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (p + 8#64) dq vPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗
      VecElemTail block vPtr dq vCap v) ⊢
    SpqrByteVecOwn block p dq v :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_vec_elem block p vPtr dq vCap v hp24 hv_le hv63 hvNe hvBd

theorem pack_byteVecCapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (fullBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : fullBs.length ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      ptsTo bufPtr .full fullBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length)) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap fullBs :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_byteVecCapOwn vecPtr bufPtr cap fullBs hpos hvec24 hlen h63 hne hbd

/-! ## 2. Pre-Reserved `bytes::encode_repeated` (`ratchet_bytes_encode_repeated_cap_atom_ok`) -/

private abbrev CapRepPost (block : BitVec 64 → Nat → SepProp)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vssFull : List (List (BitVec 8))) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 128 ∗
      (SpqrByteVecSliceOwn block slicePtr dq vssFull ∗
       SpqrByteVecCapOwn vecPtr bufPtr cap outFull)

private theorem enc_rep_cap_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (vecPtr bufPtr curSlicePtr : BitVec 64) (dq : Dfrac)
    (vs : List (List (BitVec 8))) (v curBs : List (BitVec 8))
    (doneSlice : SepProp) (cap : Nat)
    (post : BitVec 64 → SepProp)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap)
    (hs : EncRepSavedRegs rb rCur)
    (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)
    (hx24 : rCur.x24 = BitVec.ofNat 64 (24 * (v :: vs).length))
    (hx25 : rCur.x25 = curSlicePtr + 16#64)
    (hlatch : ∀ {rL : MachineRegs},
      EncRepSavedRegs rb rL → rL.x19 = vecPtr →
      rL.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 →
      rL.x24 = BitVec.ofNat 64 (24 * (v :: vs).length) →
      rL.x25 = curSlicePtr + 16#64 →
      Reaches onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id + 0x54#64)
        (ctx ∗ regsOwn rL ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
          SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v))
        post) :
    Reaches onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id + 0x60#64)
      (ctx ∗ regsOwn rCur ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
        SpqrByteVecOwn block curSlicePtr dq v ∗
        SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs)
      post := by
  have hcode := ctx_code_rep hctx
  have hvarint := ctx_code_enc hctx
  have hv48 := hpl.no_veneers ratchetBytesEncodeRepeatedAtom.id 0x48
  have hv6c := hpl.no_veneers ratchetBytesEncodeRepeatedAtom.id 0x6c
  have hv78 := hpl.no_veneers ratchetBytesEncodeRepeatedAtom.id 0x78
  dsimp only [EncRepStackFrame]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
      x24 := BitVec.ofNat 64 (24 * (v :: vs).length), x25 := curSlicePtr + 16#64,
      sp := rb.sp - 80#64 } by
    cases rCur; dsimp at hx19 hx20 hx24 hx25 hsp_r
    subst hx19 hx20 hx24 hx25 hsp_r; rfl]
  have hfit_split :
      curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length + v.length ≤ cap := by
    simpa [encodeBytesUncond, List.length_append, Nat.add_assoc] using hfit_elem
  rw [unpack_vec_elem]
  sym_open_inv as ⟨vCap, vPtr, hv24, hv_le, hv63, hvNe, hvBd⟩
  sym_steps
  have hcall1 := ratchet_encode_varint_cap_code_ok (onExit := onExit)
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap curBs hvarint
  have hkey_fit :
      curBs.length + (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length ≤ cap := by
    change curBs.length + (encodeKey tag .lengthDelimited).length ≤ cap; omega
  sym_call hcall1
  have hs1 := encRepSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  sym_steps
  have hcall2 := ratchet_encode_varint_cap_code_ok (onExit := onExit)
    (BitVec.ofNat 64 v.length) vecPtr bufPtr cap (curBs ++ encodeKey tag .lengthDelimited) hvarint
  have hpure2 :
      BitVec.ofNat 64 v.length = BitVec.ofNat 64 v.length ∧ vecPtr = vecPtr ∧
      (curBs ++ encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ cap :=
    ⟨rfl, rfl, by rw [List.length_append]; omega⟩
  sym_call hcall2
  have hs2 := encRepSavedRegs_after_call hs1 ‹CalleeSavedPreserved _ _›
  generalize hmid_def :
      (curBs ++ encodeKey tag .lengthDelimited) ++ encodeVarint (BitVec.ofNat 64 v.length) = midBs
  have hmid_len : midBs.length =
      curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length := by
    rw [← hmid_def]; simp [List.length_append, Nat.add_assoc]
  have hnext_eq : midBs ++ v = curBs ++ encodeBytesUncond tag v := by
    rw [← hmid_def]; simp [encodeBytesUncond, List.append_assoc]
  have hpos_cap : 1 ≤ cap := by have := encodeVarint_len_pos (BitVec.ofNat 64 v.length); omega
  have hc0 : cap ≠ 0 := by omega
  sym_open_inv SpqrByteVecCapOwn as ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩
  simp only [hc0, ↓reduceIte]
  sym_steps; sym_branch hhi
  · exfalso
    have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : v.length < 2 ^ 63)).mp (by simpa using hhi)
    omega
  · sym_branch hnz
    · have hv_pos : 1 ≤ v.length :=
        (bv64_ofNat_ne_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
      rw [vecElemTail_pos block vPtr dq vCap v (by omega)]
      rw [uninit_split_at bufPtr midBs.length v.length cap (by omega) hbufBd]
      sym_steps
      have hm := ctx_memcpy_uninit_ok (onExit := onExit) dq v hpl hctx
      have hpure_m :
          v.length = (BitVec.ofNat 64 v.length).toNat ∧
          (bufPtr + BitVec.ofNat 64 midBs.length).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 ∧
          vPtr.toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 := by
        have hv64 : v.length < 2 ^ 64 := by omega
        have hm64 : midBs.length < 2 ^ 64 := by omega
        have hadd : (bufPtr + BitVec.ofNat 64 midBs.length).toNat = bufPtr.toNat + midBs.length := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
            Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midBs.length < 2 ^ 64)]
        refine ⟨?_, ?_, ?_⟩
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
        · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
      sym_call hm
      have hs3 := encRepSavedRegs_after_call hs2 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨_⟩
      sym_steps to 0x54
      sep_rw [Entails.of_eq (ptsTo_append_at bufPtr midBs v (by omega))]
      rw [bv64_add_ofNat midBs.length v.length]
      have hml : (curBs ++ encodeBytesUncond tag v).length = midBs.length + v.length := by
        rw [← hnext_eq, List.length_append]
      rw [← hml, hnext_eq]
      sep_rw [Entails.of_eq (vecElemTail_pos block vPtr dq vCap v (by omega)).symm]
      sep_rw [pack_vec_elem block curSlicePtr vPtr dq vCap v hv24 hv_le hv63 hvNe hvBd]
      sep_rw [pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
        hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd]
      apply reaches_perm_after_2
      · exact hlatch (encRepSavedRegs_step hs3) rfl rfl rfl rfl
      · dsimp only [EncRepStackFrame]; sep_perm
    · have hv0 : v.length = 0 :=
        (bv64_ofNat_eq_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
      have hm_eq : midBs = curBs ++ encodeBytesUncond tag v := by
        simpa [List.eq_nil_of_length_eq_zero hv0] using hnext_eq
      sym_steps to 0x54
      rw [hm_eq]
      sep_rw [pack_vec_elem block curSlicePtr vPtr dq vCap v hv24 hv_le hv63 hvNe hvBd]
      sep_rw [pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
        hpos_cap hvec24 (by rw [← hm_eq]; exact hmid_le) hcap63 hbufNe hbufBd]
      apply reaches_perm_after_2
      · exact hlatch (encRepSavedRegs_step hs2) rfl rfl rfl rfl
      · dsimp only [EncRepStackFrame]; sep_perm

private theorem enc_rep_cap_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vssFull : List (List (BitVec 8))) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_full : 128 ≤ rb.sp.toNat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (curSlicePtr : BitVec 64) (curBs : List (BitVec 8)) (doneSlice : SepProp)
      {rCur : MachineRegs},
      curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap →
      curBs ++ encodeRepeatedBytes tag (v :: vs) = outFull →
      (doneSlice ∗ SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ⊢
        SpqrByteVecSliceOwn block slicePtr dq vssFull) →
      EncRepSavedRegs rb rCur → rCur.x19 = vecPtr →
      rCur.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 →
      rCur.x24 = BitVec.ofNat 64 (24 * (v :: vs).length) →
      rCur.x25 = curSlicePtr + 16#64 →
      Reaches onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id + 0x60#64)
        (ctx ∗ regsOwn rCur ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
          SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs)
        (CapRepPost block slicePtr vecPtr bufPtr dq vssFull cap outFull rb) := by
  have hcode := ctx_code_rep hctx
  intro vs
  induction vs with
  | nil =>
    intro v curSlicePtr curBs doneSlice rCur hslice_bd hfit hout hclose hs hx19 hx20 hx24 hx25
    refine enc_rep_cap_iter block tag vecPtr bufPtr curSlicePtr dq [] v curBs doneSlice cap
      _ rb hsp hpl hctx (by simpa [encodeRepeatedBytes] using hfit) hs hx19 hx20 hx24 hx25 ?_
    intro rL hsL hx19L hx20L hx24L hx25L
    dsimp only [EncRepStackFrame, CapRepPost]
    have hsp_r := hsL.1
    conv => arg 3; arg 2; arg 1; rw [show rL = { rL with
        x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
        x24 := BitVec.ofNat 64 (24 * [v].length), x25 := curSlicePtr + 16#64,
        sp := rb.sp - 80#64 } by
      cases rL; dsimp at hx19L hx20L hx24L hx25L hsp_r
      subst hx19L hx20L hx24L hx25L hsp_r; rfl]
    sym_steps; sym_stack_free
    have hcs_cur := hsL.2
    rw [show curBs ++ encodeBytesUncond tag v = outFull by simpa [encodeRepeatedBytes] using hout]
    have hsl : (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v ∗ emp) ⊢
        SpqrByteVecSliceOwn block slicePtr dq vssFull :=
      Entails.trans (by dsimp [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm) hclose
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    sep_rw [hsl]; sep_frame
  | cons vNext vsRest ih =>
    intro v curSlicePtr curBs doneSlice rCur hslice_bd hfit hout hclose hs hx19 hx20 hx24 hx25
    have hm_bd : 24 * ((vNext :: vsRest).length + 1) ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hslice_bd ⊢; omega
    have hfit_split :
        curBs.length + (encodeBytesUncond tag v).length +
          (encodeRepeatedBytes tag (vNext :: vsRest)).length ≤ cap := by
      simpa [encodeRepeatedBytes, List.length_append, Nat.add_assoc] using hfit
    let nextBs := curBs ++ encodeBytesUncond tag v
    refine enc_rep_cap_iter block tag vecPtr bufPtr curSlicePtr dq (vNext :: vsRest) v curBs
      doneSlice cap _ rb hsp hpl hctx (by omega) hs hx19 hx20 hx24 hx25 ?_
    intro rL hsL hx19L hx20L hx24L hx25L
    dsimp only [EncRepStackFrame]
    have hsp_r := hsL.1
    conv => arg 3; arg 2; arg 1; rw [show rL = { rL with
        x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
        x24 := BitVec.ofNat 64 (24 * ((vNext :: vsRest).length + 1)), x25 := curSlicePtr + 16#64,
        sp := rb.sp - 80#64 } by
      cases rL; dsimp at hx19L hx20L hx24L hx25L hsp_r
      subst hx19L hx20L hx24L hx25L hsp_r; rfl]
    sym_steps; sym_branch heq24
    · exfalso; have hm0 := (latch_beq24_iff hm_bd).mp (by simpa using heq24); simp at hm0
    · apply reaches_perm_from_2nd
      · refine ih vNext (curSlicePtr + 24#64) nextBs
          (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v)
          (next_slice_bound (by simp) hslice_bd) (by rw [List.length_append]; omega)
          (by simpa [nextBs, encodeRepeatedBytes, List.append_assoc] using hout)
          (Entails.trans (by dsimp [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm) hclose)
          (encRepSavedRegs_step hsL) rfl rfl (latch_sub24_eq hm_bd) (ptr_step24_eq curSlicePtr)
      · dsimp only [EncRepStackFrame, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm

/-- Pre-reserved `prost::encoding::bytes::encode_repeated` (`ratchetBytesEncodeRepeatedAtom`, `59i`). -/
theorem ratchet_bytes_encode_repeated_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id) ctx
      (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs) := by
  have hcode := ctx_code_rep hctx
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [prostBytesEncodeRepeatedCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧
        rb.x2 = BitVec.ofNat 64 vss.length ∧ rb.x3 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
        bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 128 ∗
        SpqrByteVecSliceOwn block slicePtr dq vss ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, _, _, hslice_bd, hfit⟩ => ?_)
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with
      x1 := slicePtr, x2 := BitVec.ofNat 64 vss.length, x3 := vecPtr } by
    cases rb; dsimp at hx1 hx2 hx3; subst hx1 hx2 hx3; rfl]
  cases vss with
  | nil =>
    sym_steps; have hcs_cur : CalleeSavedPreserved rb rb := {}
    simp only [encodeRepeatedBytes, List.foldr_nil, List.append_nil]; sym_ret
  | cons v0 vsRest =>
    refine reaches_stack_bound (sp := rb.sp) (n := 128) (by sep_frame; exact Entails.rfl) fun hsp_full => ?_
    sym_branch hcbz
    · exfalso; have h0 := (bv64_ofNat_eq_zero_iff (by omega : (v0 :: vsRest).length < 2 ^ 64)).mp (by simpa using hcbz); simp at h0
    · sym_stack_alloc 80; sym_steps to 0x60
      have hs0 : EncRepSavedRegs rb { rb with
          x1 := slicePtr, x2 := BitVec.ofNat 64 (v0 :: vsRest).length, x3 := vecPtr,
          x8 := BitVec.ofNat 64 (v0 :: vsRest).length + (BitVec.ofNat 64 (v0 :: vsRest).length <<< 1),
          x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 2#64), x19 := vecPtr,
          x20 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0 <<< 3))),
          x24 := (BitVec.ofNat 64 (v0 :: vsRest).length + (BitVec.ofNat 64 (v0 :: vsRest).length <<< 1)) <<< 3,
          x25 := slicePtr + 16#64, x29 := rb.sp - 80#64, sp := rb.sp - 80#64 } := ⟨rfl, {}⟩
      apply reaches_perm_from_2nd
      · refine enc_rep_cap_loop block tag slicePtr vecPtr bufPtr dq (v0 :: vsRest) cap
          (bs ++ encodeRepeatedBytes tag (v0 :: vsRest)) rb hsp hsp_full hpl hctx
          vsRest v0 slicePtr bs emp hslice_bd hfit rfl (by sep_perm)
          (encRepSavedRegs_step hs0) rfl (key_orr_eq hx0) (stride24_calc_eq (by simp at hslice_bd ⊢; omega)) rfl
      · dsimp only [EncRepStackFrame, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
