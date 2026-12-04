/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b

/-!
# `try_decrypt_with_state<Coins>` `x29`-Preserving Receiver-Chain Trim Loop (`Cli.HandshakeTryDecrypt3t`)

Proves `trim_loop_x29` (`+0xb04..+0xba8`), preserving `rb'.x29 = rb.x29` (`spF + 0x580`) for Stage 4
frame-pointer addressing in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3t

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc sepExists_intro sepImp_mp ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit
  SimdCsEq simdCsEq_upd)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30
  handshake_drop_glue_chain_of_code)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx td_ctx_drop_chain leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a (hrm_memmove_in_buf_ok reloc_protoChainSlice
  protoChainOwn_word0_and_tail96)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (absorb_pts)

attribute [local simp]
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30

private theorem readSlice_merge (bs : List (BitVec 8)) (i m n : Nat) :
    Carbon.Pure.readSlice bs i m ++ Carbon.Pure.readSlice bs (i + m) n = Carbon.Pure.readSlice bs i (m + n) := by
  dsimp only [Carbon.Pure.readSlice]; rw [← List.drop_drop, ← List.take_add]

private theorem ptsTo_merge_slice (a b : BitVec 64) (bs : List (BitVec 8)) (i m n : Nat)
    (h : i + m + n ≤ bs.length) (hab : a + BitVec.ofNat 64 m = b) (hmn : m + n ≤ 2 ^ 64) :
    (ptsTo a .full (Carbon.Pure.readSlice bs i m) ∗ ptsTo b .full (Carbon.Pure.readSlice bs (i + m) n)) =
    ptsTo a .full (Carbon.Pure.readSlice bs i (m + n)) := by
  have hm : (Carbon.Pure.readSlice bs i m).length = m := by simp [Carbon.Pure.readSlice]; omega
  have hn : (Carbon.Pure.readSlice bs (i + m) n).length = n := by simp [Carbon.Pure.readSlice]; omega
  have s := (ptsTo_append (addr := a) (dq := .full) (bs1 := Carbon.Pure.readSlice bs i m)
    (bs2 := Carbon.Pure.readSlice bs (i + m) n) (by rw [hm, hn]; exact hmn)).symm
  rw [hm, hab, readSlice_merge] at s; exact s

private theorem leBytes128_slice32_0 (bs : List (BitVec 8)) (i : Nat) (h : i + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs i 32) 0) = Carbon.Pure.readSlice bs i 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [Carbon.Pure.readSlice]; omega)]
  dsimp only [Carbon.Pure.readSlice]; simp [List.take_take]

private theorem leBytes128_slice32_16 (bs : List (BitVec 8)) (i : Nat) (h : i + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs i 32) 16) = Carbon.Pure.readSlice bs (i + 16) 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [Carbon.Pure.readSlice]; omega)]
  dsimp only [Carbon.Pure.readSlice]; simp [List.drop_take, List.drop_drop, List.take_take]

private theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    Carbon.Pure.writeSlice (headBs ++ tailBs) 0 (Carbon.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold Carbon.Pure.writeSlice Carbon.Pure.readSlice; simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

set_option maxHeartbeats 400000 in
private theorem trim_one_step_x29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF bufPtr : BitVec 64) (cap : Nat) (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (rb0 rb : MachineRegs) (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap) (h104lt : 104 * cap < 2 ^ 63)
    (hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) (hchle : (ch0 :: rest).length ≤ cap)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x500#64) (hx24 : rb.x24 = spF + 0x190#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (ch0 :: rest).length) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb10#64) (pl.atomAddr tryDecryptWithStateAtom.id + 0xba0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
        ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (cap - (ch0 :: rest).length)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spF ∧ rb'.x29 = rb.x29 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
          rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x24 = spF + 0x190#64 ∧
          rb'.x25 = rb.x25 ∧ rb'.x26 = BitVec.ofNat 64 rest.length ∧ rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 rest.length) ∗ ProtoChainSliceOwn m.Block bufPtr .full rest ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rest.length)) (104 * (cap - rest.length)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa) := by
  have hven_mm := hpl.no_veneers tryDecryptWithStateAtom.id 0xb58
  have hven_dr := hpl.no_veneers tryDecryptWithStateAtom.id 0xb98
  let k := rest.length
  have hk_chle : k + 1 ≤ cap := by simpa [List.length_cons, k] using hchle
  unfold ReachesAt
  rw [show ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) =
    (ProtoChainOwn m.Block bufPtr .full ch0 ∗ ProtoChainSliceOwn m.Block (bufPtr + 104#64) .full rest) from rfl]
  refine Reaches.mono_pre (by
    sep_rw [protoChainOwn_word0_and_tail96 (dst := spF + 0x190#64) (by bv_omega),
            reloc_protoChainSlice m.Block .full rest (bufPtr + 104#64) bufPtr (by omega)]
    exact Entails.rfl) ?_
  sym_open_inv as ⟨restBs, w0, tail96, hrestBs, ht96, hw0_ne⟩
  let lenW := BitVec.ofNat 64 (k + 1)
  have hr0 : rb = { rb with sp := spF, x23 := spF + 0x500#64, x24 := spF + 0x190#64, x26 := lenW } := by
    rcases rb with ⟨⟩; dsimp only [lenW, k] at hsp hx23 hx24 hx26 ⊢
    rw [List.length_cons] at hx26; rw [hsp, hx23, hx24, hx26]
  rw [congrArg regsOwn hr0]; sym_steps to 0xb58; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (repeat rw [leBytes128_word128_exact (by simp [Carbon.Pure.readSlice, ht96])])
  let headBs := leBytes64 w0 ++ tail96
  have hhead_len : headBs.length = 104 := by simp [headBs, leBytes64, ht96]
  have hmerge_buf : (ptsToU64 bufPtr .full w0 ∗ ptsTo (bufPtr + 8#64) .full tail96 ∗
      ptsTo (bufPtr + 104#64) .full restBs) = ptsTo bufPtr .full (headBs ++ restBs) := by
    dsimp only [ptsToU64, headBs]
    have sa := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail96) (by simp [ht96])).symm
    have sb := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := leBytes64 w0 ++ tail96) (bs2 := restBs) (by simp [ht96, hrestBs]; omega)).symm
    rw [show (leBytes64 w0).length = 8 from rfl] at sa
    rw [show (leBytes64 w0 ++ tail96).length = 104 by simp [ht96]] at sb
    rw [← sepConj_assoc, sa, sb]
  refine reaches_apply_sub (Entails.of_eq hmerge_buf) (by sep_frame; exact Entails.rfl) ?_
  have hx2_raw : 0xffffffffffffff98#64 + lenW * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * k) := by
    change -104#64 + lenW * 104#64 = BitVec.ofNat 64 (104 * k); dsimp only [lenW]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : (-104#64 : BitVec 64).toNat = 2 ^ 64 - 104 := rfl; rw [h1]; omega
  have hx2_tn : (BitVec.ofNat 64 (104 * k)).toNat = 104 * k := by rw [BitVec.toNat_ofNat]; omega
  rw [hx2_raw]
  have hmm_pre : bufPtr = bufPtr + BitVec.ofNat 64 0 ∧ bufPtr + 104#64 = bufPtr + BitVec.ofNat 64 104 ∧
      0 + (BitVec.ofNat 64 (104 * k)).toNat ≤ (headBs ++ restBs).length ∧
      104 + (BitVec.ofNat 64 (104 * k)).toNat ≤ (headBs ++ restBs).length ∧
      (BitVec.ofNat 64 (104 * k)).toNat < 2 ^ 63 ∧ bufPtr.toNat + (headBs ++ restBs).length ≤ 2 ^ 64 := by
    rw [hx2_tn]; refine ⟨by simp, rfl, ?_, ?_, by omega, ?_⟩ <;> simp only [List.length_append, hhead_len, hrestBs] <;> omega
  obtain ⟨_, _, _, _, _, _⟩ := hmm_pre
  sym_call (hrm_memmove_in_buf_ok bufPtr (headBs ++ restBs) 0 104 hpl hndef_mc hctx)
  have hcs1 := ‹CalleeSavedPreserved _ _›; have hs1 := simdCsEq_call hsimd hcs1
  have hshift : Carbon.Pure.writeSlice (headBs ++ restBs) 0 (Carbon.Pure.readSlice (headBs ++ restBs) 104 (104 * k)) =
      restBs ++ (headBs ++ restBs).drop (104 * k) := by
    have := writeSlice_shift_left headBs restBs; rwa [hhead_len, hrestBs] at this
  rw [hx2_tn, hshift]
  let rem104 := (headBs ++ restBs).drop (104 * k)
  have hrem104 : rem104.length = 104 := by dsimp [rem104]; rw [List.length_drop, List.length_append, hhead_len, hrestBs]; omega
  have hsplit_post := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := restBs) (bs2 := rem104) (by simp [hrestBs, hrem104]; omega)
  rw [hrestBs] at hsplit_post; sep_rw [Entails.of_eq hsplit_post]
  refine reaches_apply_sub (sepImp_mp (ptsTo bufPtr .full restBs) (ProtoChainSliceOwn m.Block bufPtr .full rest)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_merge_slice (spF + 0x500#64) (spF + 0x510#64) tail96 0 16 16 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide))) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_merge_slice (spF + 0x520#64) (spF + 0x530#64) tail96 32 16 16 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide))) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_merge_slice (spF + 0x540#64) (spF + 0x550#64) tail96 64 16 16 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide))) (by sep_frame; exact Entails.rfl) ?_
  have hs32_0 : (Carbon.Pure.readSlice tail96 0 (16 + 16)).length = 32 := by simp [Carbon.Pure.readSlice, ht96]
  have hs32_32 : (Carbon.Pure.readSlice tail96 32 (16 + 16)).length = 32 := by simp [Carbon.Pure.readSlice, ht96]
  have hs32_64 : (Carbon.Pure.readSlice tail96 64 (16 + 16)).length = 32 := by simp [Carbon.Pure.readSlice, ht96]
  sym_steps to 0xb68; sym_branch hcmn
  · exfalso; simp only [beq_iff_eq] at hcmn; exact hw0_ne (by bv_omega)
  · sym_steps to 0xb98; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [leBytes128_slice32_0 tail96 0 (by omega), leBytes128_slice32_16 tail96 0 (by omega),
        leBytes128_slice32_0 tail96 32 (by omega), leBytes128_slice32_16 tail96 32 (by omega),
        leBytes128_slice32_0 tail96 64 (by omega), leBytes128_slice32_16 tail96 64 (by omega)]
    dsimp only [Nat.zero_add, Nat.reduceAdd]
    have hm198 : (ptsTo (spF + 0x198#64) .full (Carbon.Pure.readSlice tail96 0 16) ∗
        ptsTo (spF + 0x1a8#64) .full (Carbon.Pure.readSlice tail96 16 16) ∗
        ptsTo (spF + 0x1b8#64) .full (Carbon.Pure.readSlice tail96 32 16) ∗
        ptsTo (spF + 0x1c8#64) .full (Carbon.Pure.readSlice tail96 48 16) ∗
        ptsTo (spF + 0x1d8#64) .full (Carbon.Pure.readSlice tail96 64 16) ∗
        ptsTo (spF + 0x1e8#64) .full (Carbon.Pure.readSlice tail96 80 16)) ⊢
        ptsTo (spF + 0x198#64) .full tail96 := by
      rw [ptsTo_merge_slice (spF + 0x1d8#64) (spF + 0x1e8#64) tail96 64 16 16 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide),
          ptsTo_merge_slice (spF + 0x1c8#64) (spF + 0x1d8#64) tail96 48 16 32 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide),
          ptsTo_merge_slice (spF + 0x1b8#64) (spF + 0x1c8#64) tail96 32 16 48 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide),
          ptsTo_merge_slice (spF + 0x1a8#64) (spF + 0x1b8#64) tail96 16 16 64 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide),
          ptsTo_merge_slice (spF + 0x198#64) (spF + 0x1a8#64) tail96 0 16 80 (by omega) (by rw [BitVec.add_assoc]; rfl) (by decide),
          Carbon.Pure.readSlice_zero_exact ht96]; exact Entails.rfl
    refine reaches_apply_sub hm198 (by sep_frame; exact Entails.rfl) ?_
    have hpack_ch0 : (((ptsToU64 (spF + 0x190#64) .full w0 ∗ ptsTo (spF + 0x198#64) .full tail96) -∗
        ProtoChainOwn m.Block (spF + 0x190#64) .full ch0) ∗ ptsTo (spF + 0x190#64) .full (leBytes64 w0) ∗
        ptsTo (spF + 0x198#64) .full tail96) ⊢ ProtoChainOwn m.Block (spF + 0x190#64) .full ch0 := by
      dsimp only [ptsToU64]; exact sepImp_mp _ _
    refine reaches_apply_sub hpack_ch0 (by sep_frame; exact Entails.rfl) ?_
    sym_call (handshake_drop_glue_chain_of_code m (spF + 0x190#64) ch0 pa sa hpl (td_ctx_drop_chain hctx) hrt hm)
    have hcs2 := ‹CalleeSavedPreserved _ _›; have hs2 := simdCsEq_call hs1 hcs2
    sym_steps to 0xba0; rw [show lenW - 1#64 = BitVec.ofNat 64 k by dsimp [lenW]; bv_omega]
    refine reaches_forget_ptsTo (spF + 0x500#64) 32 (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.readSlice, ht96]) ?_
    refine absorb_pts (spF + 0x500#64) (spF + 0x520#64) 32 32 (by decide) (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.readSlice, ht96]) ?_
    refine absorb_pts (spF + 0x500#64) (spF + 0x540#64) 64 32 (by decide) (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.readSlice, ht96]) ?_
    refine reaches_forget_ptsTo (bufPtr + BitVec.ofNat 64 (104 * k)) 104 (by sep_frame; exact Entails.rfl) hrem104 ?_
    refine reaches_merge_uninit (bufPtr + BitVec.ofNat 64 (104 * k)) 104 (104 * (cap - (ch0 :: rest).length))
      (by simp only [List.length_cons]; omega)
      (by rw [show (bufPtr + BitVec.ofNat 64 (104 * k)) + BitVec.ofNat 64 104 =
            bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length) by simp only [List.length_cons, k]; bv_omega]
          sep_frame; exact Entails.rfl) ?_
    rw [show 104 + 104 * (cap - (ch0 :: rest).length) = 104 * (cap - k) by simp only [List.length_cons, k]; omega]
    sym_bind_regs rbEnd; have hs_end := simdCsEq_upd hs2 rfl
    sep_rw [Entails.of_eq (rfl : ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 k)) = ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 k))]
    sym_pack_post [rbEnd]

set_option maxHeartbeats 400000 in
private theorem trim_inner_x29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF bufPtr : BitVec 64) (cap : Nat) (rb0 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap) (hvhdr : (spF + 0x38#64).toNat + 24 ≤ 2 ^ 64)
    (hcap63 : cap < 2 ^ 63) (h104lt : 104 * cap < 2 ^ 63) (hbnz : bufPtr ≠ 0#64)
    (hbal : bufPtr.toNat % 8 = 0) (hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    ∀ (steps : Nat) (ch0 : ProtoChainData) (rest : List ProtoChainData) (rb : MachineRegs),
      rest.length = steps + 5 → (ch0 :: rest).length ≤ cap →
      rb.sp = spF → rb.x23 = spF + 0x500#64 → rb.x24 = spF + 0x190#64 →
      rb.x26 = BitVec.ofNat 64 (ch0 :: rest).length → SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb10#64) (pl.atomAddr tryDecryptWithStateAtom.id + 0xba8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x40#64) .full bufPtr ∗ ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
          ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (cap - (ch0 :: rest).length)) ∗
          m.Block bufPtr (104 * cap) ∗ ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x29 = rb.x29 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
            rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x25 = rb.x25 ∧ rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF stackCap ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full (rest.drop steps) ∗
          ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa) := by
  intro steps; induction steps with
  | zero =>
    intro ch0 rest rb hrest_len hchle hsp hx23 hx24 hx26 hsimd; unfold ReachesAt
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (trim_one_step_x29 m pa sa stackCap hpl hndef_mc hctx hcode hrt hm spF bufPtr cap ch0 rest rb0 rb
        hsp_al hsp_top hcap_stk h104lt hbbnd hchle hsp hx23 hx24 hx26 hsimd) ?_
    sym_open_inv as ⟨rb1, h1_sp, h1_29, h1_19, h1_20, h1_21, h1_22, h1_23, _, h1_25, h1_26, h1_28, h1_simd⟩
    rw [Nat.zero_add] at hrest_len
    have hr1 : rb1 = { rb1 with sp := spF, x26 := 5#64 } := by
      rcases rb1 with ⟨⟩; dsimp only at h1_sp h1_26 ⊢; rw [hrest_len] at h1_26; rw [h1_sp, h1_26]
    rw [hr1, hrest_len]; sym_steps to 0xba8; sym_bind_regs rbEnd; rw [List.drop_zero]
    have hpack_v : (ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full 5#64 ∗ ProtoChainSliceOwn m.Block bufPtr .full rest ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * 5)) (104 * (cap - 5)) ∗ m.Block bufPtr (104 * cap)) ⊢
        VecProtoChainOwn m.Block (spF + 0x38#64) .full rest := by
      have hc_ne0 : cap ≠ 0 := by simp only [List.length_cons, hrest_len] at hchle; omega
      dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [hc_ne0, ↓reduceIte, hrest_len, BitVec.add_assoc, BitVec.reduceAdd]
      rw [pure_eq_emp ⟨hvhdr, by simp only [List.length_cons, hrest_len] at hchle; omega, hcap63, h104lt, hbnz, hbal, hbbnd⟩, emp_sepConj]
      exact Entails.rfl
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbEnd ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full rest ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.trans (by sep_perm) hpack_v) ?_
    have hs_end := simdCsEq_upd h1_simd rfl; sym_pack_post [rbEnd]
  | succ s ih =>
    intro ch0 rest rb hrest_len hchle hsp hx23 hx24 hx26 hsimd
    cases rest with
    | nil => simp at hrest_len
    | cons ch1 rest2 =>
      unfold ReachesAt
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_one_step_x29 m pa sa stackCap hpl hndef_mc hctx hcode hrt hm spF bufPtr cap ch0 (ch1 :: rest2) rb0 rb
          hsp_al hsp_top hcap_stk h104lt hbbnd hchle hsp hx23 hx24 hx26 hsimd) ?_
      sym_open_inv as ⟨rb1, h1_sp, h1_29, h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, h1_25, h1_26, h1_28, h1_simd⟩
      let k := (ch1 :: rest2).length
      have hk_ge6 : 6 ≤ k := by dsimp [k]; simp only [List.length_cons] at hrest_len ⊢; omega
      have hk_le : k ≤ cap := by simp only [List.length_cons] at hchle; exact Nat.le_of_succ_le hchle
      let kw := BitVec.ofNat 64 k
      have hr1 : rb1 = { rb1 with sp := spF, x26 := kw } := by
        rcases rb1 with ⟨⟩; dsimp only [kw, k] at h1_sp h1_26 ⊢; rw [h1_sp, h1_26]
      rw [hr1]; dsimp only [kw]; sym_steps to 0xba4; sym_branch hbhi
      · sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih ch1 rest2 rbNext (by simp only [List.length_cons] at hrest_len; omega) hk_le
            rfl (by simpa [rbNext] using h1_23) (by simpa [rbNext] using h1_24) rfl (simdCsEq_upd h1_simd rfl)) ?_
        sym_open_inv as ⟨rbEnd, he_sp, he_29, he_19, he_20, he_21, he_22, he_23, he_25, he_28, he_simd⟩
        rw [show (ch1 :: rest2).drop (s + 1) = rest2.drop s from rfl]
        have hx29' := he_29.trans h1_29; have hx19' := he_19.trans h1_19; have hx20' := he_20.trans h1_20
        have hx21' := he_21.trans h1_21; have hx22' := he_22.trans h1_22; have hx25' := he_25.trans h1_25
        have hx28' := he_28.trans h1_28; sym_pack_post [rbEnd]
      · exfalso
        have htn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_false_iff_not, BitVec.lt_def, htn, show (5#64 : BitVec 64).toNat = 5 from rfl] at hbhi; omega

/-- `x29`-preserving receiver-chain trim loop (`+0xb04..+0xba8`). -/
theorem trim_loop_x29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF : BitVec 64) (chs : List ProtoChainData) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap) (hsp : rb.sp = spF)
    (hx23 : rb.x23 = spF + 0x500#64) (hx26 : rb.x26 = BitVec.ofNat 64 chs.length) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb04#64) (pl.atomAddr tryDecryptWithStateAtom.id + 0xba8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spF ∧ rb'.x29 = rb.x29 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
          rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x25 = rb.x25 ∧ rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF stackCap ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full (chs.drop (chs.length - 5)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hvhdr, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩
  let lenW := BitVec.ofNat 64 chs.length
  have hr0 : rb = { rb with sp := spF, x23 := spF + 0x500#64, x26 := lenW } := by
    rcases rb with ⟨⟩; dsimp only [lenW] at hsp hx23 hx26 ⊢; rw [hsp, hx23, hx26]
  rw [hr0]; dsimp only [lenW]; sym_steps to 0xb08; sym_branch hblo
  · have hle5 : chs.length ≤ 5 := by
      simp only [decide_eq_true_eq, BitVec.lt_def, show (6#64 : BitVec 64).toNat = 6 from rfl] at hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hblo; omega
    rw [show chs.length - 5 = 0 by omega, List.drop_zero]; sym_bind_regs rbEnd
    have hpack_v : (ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((spF + 0x38#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((spF + 0x38#64) + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
          (if Dfrac.full = Dfrac.full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)
           else emp))) ⊢ VecProtoChainOwn m.Block (spF + 0x38#64) .full chs := by
      dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hvhdr, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩, emp_sepConj]; exact Entails.rfl
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbEnd ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.trans (by sep_perm) hpack_v) ?_
    have hs_end := simdCsEq_upd hsimd rfl; sym_pack_post [rbEnd]
  · have hge6 : 6 ≤ chs.length := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, show (6#64 : BitVec 64).toNat = 6 from rfl] at hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hblo; exact hblo
    cases hchs : chs with
    | nil => rw [hchs] at hge6; simp at hge6
    | cons ch0 rest =>
      have hc_ne0 : cap ≠ 0 := by rw [hchs] at hge6 hchle; simp only [List.length_cons] at hge6 hchle; omega
      simp only [hc_ne0, ↓reduceIte]; sym_steps to 0xb10; sym_bind_regs rbIn
      let steps := rest.length - 5
      have hrest_eq : rest.length = steps + 5 := by rw [hchs] at hge6; simp only [List.length_cons] at hge6; dsimp [steps]; omega
      rw [show (ch0 :: rest).drop ((ch0 :: rest).length - 5) = rest.drop steps by
            rw [show (ch0 :: rest).length - 5 = steps + 1 by simp only [List.length_cons, hrest_eq]; omega]; rfl,
          show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by rw [BitVec.add_assoc]; rfl,
          show (spF + 0x38#64) + 16#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_inner_x29 m pa sa stackCap hpl hndef_mc hctx hcode hrt hm spF bufPtr cap rb0 hsp_al hsp_top hcap_stk
          hvhdr hcap63 h104lt hbnz hbal hbbnd steps ch0 rest rbIn hrest_eq (by rwa [hchs] at hchle)
          rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)) ?_
      sym_open_inv as ⟨rbEnd, he_sp, he_29, he_19, he_20, he_21, he_22, he_23, he_25, he_28, he_simd⟩
      dsimp only [rbIn] at he_29 he_19 he_20 he_21 he_22 he_25 he_28; sym_pack_post [rbEnd]

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3t
