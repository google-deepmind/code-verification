/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1

/-!
# `try_decrypt_with_state<Coins>` Receiver-Chain Trim Loop (`Cli.HandshakeTryDecrypt2`)

Proves `trim_receiver_chains_loop` (`+0xb04..+0xba8`): `memmove` + `drop_glue<Chain>` loop trimming
excess receiver chains down to at most 5 entries (`chs.drop (chs.length - 5)`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc sepConj_mono_left sepExists_intro sepImp_mp ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30 handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx td_ctx_drop_chain leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a (
  hrm_memmove_in_buf_ok reloc_protoChainSlice protoChainOwn_word0_and_tail96
)

attribute [local simp]
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30

theorem reaches_apply_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hab : A ⊢ B) (hframe : P ⊢ A ∗ R) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hframe (sepConj_mono_left R hab)) hk

private theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    Carbon.Pure.writeSlice (headBs ++ tailBs) 0
      (Carbon.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold Carbon.Pure.writeSlice Carbon.Pure.readSlice
  simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

private theorem simdCsEq_call {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCsEq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 :=
  simdCsEq_step (simdCsEq_v8_15 h1 h8 h9 h10 h11 h12 h13 h14 h15) h2 rfl

private theorem leBytes128_pair_0 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]; simp [ha]

private theorem leBytes128_pair_16 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]
  simp [ha, hb]

private theorem reaches_forget_500_qwords {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {t0 t1 t2 t3 t4 t5 : List (BitVec 8)} (spF : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo (spF + 0x500#64) .full t0 ∗ ptsTo (spF + 0x510#64) .full t1 ∗
      ptsTo (spF + 0x520#64) .full t2 ∗ ptsTo (spF + 0x530#64) .full t3 ∗
      ptsTo (spF + 0x540#64) .full t4 ∗ ptsTo (spF + 0x550#64) .full t5) ∗ R)
    (ht0 : t0.length = 16) (ht1 : t1.length = 16) (ht2 : t2.length = 16)
    (ht3 : t3.length = 16) (ht4 : t4.length = 16) (ht5 : t5.length = 16)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x500#64) 96 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo (spF + 0x500#64) 16 (by sep_frame; exact Entails.rfl) ht0 ?_
  refine reaches_forget_ptsTo (spF + 0x510#64) 16 (by sep_frame; exact Entails.rfl) ht1 ?_
  refine reaches_forget_ptsTo (spF + 0x520#64) 16 (by sep_frame; exact Entails.rfl) ht2 ?_
  refine reaches_forget_ptsTo (spF + 0x530#64) 16 (by sep_frame; exact Entails.rfl) ht3 ?_
  refine reaches_forget_ptsTo (spF + 0x540#64) 16 (by sep_frame; exact Entails.rfl) ht4 ?_
  refine reaches_forget_ptsTo (spF + 0x550#64) 16 (by sep_frame; exact Entails.rfl) ht5 ?_
  refine reaches_merge_uninit (spF + 0x500#64) 16 16 (by decide)
    (by rw [show (spF + 0x500#64) + 16#64 = spF + 0x510#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x500#64) 32 16 (by decide)
    (by rw [show (spF + 0x500#64) + 32#64 = spF + 0x520#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x500#64) 48 16 (by decide)
    (by rw [show (spF + 0x500#64) + 48#64 = spF + 0x530#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x500#64) 64 16 (by decide)
    (by rw [show (spF + 0x500#64) + 64#64 = spF + 0x540#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x500#64) 80 16 (by decide)
    (by rw [show (spF + 0x500#64) + 80#64 = spF + 0x550#64 by bv_omega]; sep_frame) hk

set_option maxHeartbeats 400000 in
private theorem trim_receiver_chains_drop_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF bufPtr w0 : BitVec 64) (cap : Nat) (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (tail96 t0 t1 t2 t3 t4 t5 rem104 : List (BitVec 8))
    (rb0 rb rb1 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap)
    (h104lt : 104 * cap < 2 ^ 63) (_hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64)
    (hk_chle : rest.length + 1 ≤ cap)
    (hw0_ne : w0 ≠ 0xffffffffffffffff#64)
    (ht0 : t0.length = 16) (ht1 : t1.length = 16) (ht2 : t2.length = 16)
    (ht3 : t3.length = 16) (ht4 : t4.length = 16) (ht5 : t5.length = 16)
    (hrem104 : rem104.length = 104)
    (hmerge_190 :
      (ptsTo (spF + 0x198#64) .full t0 ∗ ptsTo (spF + 0x1a8#64) .full t1 ∗
        ptsTo (spF + 0x1b8#64) .full t2 ∗ ptsTo (spF + 0x1c8#64) .full t3 ∗
        ptsTo (spF + 0x1d8#64) .full t4 ∗ ptsTo (spF + 0x1e8#64) .full t5) =
      ptsTo ((spF + 0x190#64) + 8#64) .full tail96)
    (hsp1 : rb1.sp = spF) (h19 : rb1.x19 = rb.x19) (h20 : rb1.x20 = rb.x20)
    (h21 : rb1.x21 = rb.x21) (h22 : rb1.x22 = rb.x22)
    (h23 : rb1.x23 = spF + 0x500#64) (h24 : rb1.x24 = spF + 0x190#64)
    (h25 : rb1.x25 = rb.x25) (h26 : rb1.x26 = BitVec.ofNat 64 (rest.length + 1))
    (h27 : rb1.x27 = w0) (h28 : rb1.x28 = rb.x28) (hs_1 : SimdCsEq rb0 rb1) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb5c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
        ProtoChainSliceOwn m.Block bufPtr .full rest ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (104 * rest.length)) .full rem104 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length))
          (104 * (cap - (ch0 :: rest).length)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗
        ((ptsToU64 (spF + 0x190#64) .full w0 ∗ ptsTo ((spF + 0x190#64) + 8#64) .full tail96) -∗
          ProtoChainOwn m.Block (spF + 0x190#64) .full ch0) ∗
        ptsTo (spF + 0x500#64) .full t0 ∗ ptsTo (spF + 0x510#64) .full t1 ∗
        ptsTo (spF + 0x520#64) .full t2 ∗ ptsTo (spF + 0x530#64) .full t3 ∗
        ptsTo (spF + 0x540#64) .full t4 ∗ ptsTo (spF + 0x550#64) .full t5 ∗
        m.Heap pa sa)
      (fun pc' => ⌜pc' = pl.atomAddr tryDecryptWithStateAtom.id + 0xba0#64⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
            rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x24 = spF + 0x190#64 ∧
            rb'.x25 = rb.x25 ∧ rb'.x26 = BitVec.ofNat 64 rest.length ∧
            rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF stackCap ∗
          ptsToU64 (spF + 0x40#64) .full bufPtr ∗
          ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 rest.length) ∗
          ProtoChainSliceOwn m.Block bufPtr .full rest ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rest.length))
            (104 * (cap - rest.length)) ∗
          ptsToUninit (spF + 0x190#64) 104 ∗
          ptsToUninit (spF + 0x500#64) 96 ∗
          m.Heap pa sa) := by
  have hven_dr := hpl.no_veneers tryDecryptWithStateAtom.id 0xb98
  let lenW := BitVec.ofNat 64 (rest.length + 1)
  let p23 := spF + 0x500#64
  let p24 := spF + 0x190#64
  have hr1 : rb1 = { rb1 with sp := spF, x23 := p23, x24 := p24, x26 := lenW, x27 := w0 } := by
    rcases rb1 with ⟨⟩; dsimp only [lenW, p23, p24] at hsp1 h23 h24 h26 h27 ⊢
    rw [hsp1, h23, h24, h26, h27]
  rw [hr1]; dsimp only [p23, p24]
  sym_steps to 0xb68; sym_branch hcmn
  · exfalso
    simp only [beq_iff_eq] at hcmn
    have : w0 = 0xffffffffffffffff#64 := by bv_omega
    exact hw0_ne this
  · sym_steps to 0xb98
    rw [leBytes128_pair_0 ht0 ht1, leBytes128_pair_16 ht0 ht1,
        leBytes128_pair_0 ht2 ht3, leBytes128_pair_16 ht2 ht3,
        leBytes128_pair_0 ht4 ht5, leBytes128_pair_16 ht4 ht5]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
    have hpack_ch0 :
        (((ptsToU64 (spF + 0x190#64) .full w0 ∗
            ptsTo (spF + 0x198#64) .full tail96) -∗
          ProtoChainOwn m.Block (spF + 0x190#64) .full ch0) ∗
          ptsTo (spF + 0x190#64) .full (leBytes64 w0) ∗
          (ptsTo (spF + 0x198#64) .full t0 ∗ ptsTo (spF + 0x1a8#64) .full t1 ∗
            ptsTo (spF + 0x1b8#64) .full t2 ∗ ptsTo (spF + 0x1c8#64) .full t3 ∗
            ptsTo (spF + 0x1d8#64) .full t4 ∗ ptsTo (spF + 0x1e8#64) .full t5)) ⊢
        ProtoChainOwn m.Block (spF + 0x190#64) .full ch0 := by
      rw [show (spF + 0x190#64) + 8#64 = spF + 0x198#64 by bv_omega] at hmerge_190
      rw [hmerge_190]; dsimp only [ptsToU64]
      have hp_c : ∀ (W A B : SepProp), (W ∗ A ∗ B) = (W ∗ (A ∗ B)) := by intros; sep_perm
      rw [hp_c]; exact sepImp_mp _ _
    refine reaches_apply_sub hpack_ch0 (by sep_frame; exact Entails.rfl) ?_
    sym_call (handshake_drop_glue_chain_of_code m (spF + 0x190#64) ch0 pa sa hpl (td_ctx_drop_chain hctx) hrt hm)
    have hs_2 := simdCsEq_call hs_1 ‹CalleeSavedPreserved _ _›
    have hsub1 : lenW - 1#64 = BitVec.ofNat 64 rest.length := by dsimp only [lenW]; bv_omega
    sym_steps to 0xba0
    rw [hsub1]
    refine reaches_forget_500_qwords spF (by sep_frame; exact Entails.rfl)
      ht0 ht1 ht2 ht3 ht4 ht5
      (reaches_forget_ptsTo (bufPtr + BitVec.ofNat 64 (104 * rest.length)) 104
        (by sep_frame; exact Entails.rfl) hrem104 ?_)
    refine reaches_merge_uninit (bufPtr + BitVec.ofNat 64 (104 * rest.length)) 104
      (104 * (cap - (ch0 :: rest).length)) (by simp only [List.length_cons]; omega)
      (by
        rw [show (bufPtr + BitVec.ofNat 64 (104 * rest.length)) + BitVec.ofNat 64 104 =
          bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length) by
          simp only [List.length_cons]; bv_omega]
        sep_frame; exact Entails.rfl) ?_
    rw [show 104 + 104 * (cap - (ch0 :: rest).length) = 104 * (cap - rest.length) by
      simp only [List.length_cons]; omega]
    sym_bind_regs rbEnd
    have hs_end := simdCsEq_upd hs_2 rfl
    have hp48 :
        ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) =
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 rest.length) := rfl
    sep_rw [Entails.of_eq hp48]
    sym_pack_post [rbEnd]

set_option maxHeartbeats 400000 in
/-- Single iteration (`+0xb10..+0xba0`) of the excess receiver-chain trim loop. -/
private theorem trim_receiver_chains_one_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF bufPtr : BitVec 64) (cap : Nat) (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap)
    (hcap63 : cap < 2 ^ 63) (h104lt : 104 * cap < 2 ^ 63)
    (hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64)
    (hchle : (ch0 :: rest).length ≤ cap)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x500#64) (hx24 : rb.x24 = spF + 0x190#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (ch0 :: rest).length) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb10#64)
      (pl.atomAddr tryDecryptWithStateAtom.id + 0xba0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
        ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length))
          (104 * (cap - (ch0 :: rest).length)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗
        ptsToUninit (spF + 0x500#64) 96 ∗
        m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spF ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
          rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x24 = spF + 0x190#64 ∧
          rb'.x25 = rb.x25 ∧ rb'.x26 = BitVec.ofNat 64 rest.length ∧
          rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 0x40#64) .full bufPtr ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 rest.length) ∗
        ProtoChainSliceOwn m.Block bufPtr .full rest ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rest.length))
          (104 * (cap - rest.length)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗
        ptsToUninit (spF + 0x500#64) 96 ∗
        m.Heap pa sa) := by
  have _ := hcap63
  have hven_mm := hpl.no_veneers tryDecryptWithStateAtom.id 0xb58
  have hven_dr := hpl.no_veneers tryDecryptWithStateAtom.id 0xb98
  let k := rest.length
  have hk_chle : k + 1 ≤ cap := by simpa [List.length_cons, k] using hchle
  have hdst190 : (spF + 0x190#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hdst_buf : bufPtr.toNat + 104 * k ≤ 2 ^ 64 := by omega
  unfold ReachesAt
  rw [show ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) =
    (ProtoChainOwn m.Block bufPtr .full ch0 ∗
      ProtoChainSliceOwn m.Block (bufPtr + 104#64) .full rest) from rfl]
  refine Reaches.mono_pre
    (by
      sep_rw [protoChainOwn_word0_and_tail96 (dst := spF + 0x190#64) hdst190,
              reloc_protoChainSlice m.Block .full rest (bufPtr + 104#64) bufPtr hdst_buf]
      exact Entails.rfl) ?_
  sym_open_inv as ⟨restBs, w0, tail96, hrestBs, ht96, hw0_ne⟩
  let t0 := tail96.take 16
  let t1 := (tail96.drop 16).take 16
  let t2 := (tail96.drop 32).take 16
  let t3 := (tail96.drop 48).take 16
  let t4 := (tail96.drop 64).take 16
  let t5 := tail96.drop 80
  have ht0 : t0.length = 16 := by simp [t0, ht96]
  have ht1 : t1.length = 16 := by simp [t1, ht96]
  have ht2 : t2.length = 16 := by simp [t2, ht96]
  have ht3 : t3.length = 16 := by simp [t3, ht96]
  have ht4 : t4.length = 16 := by simp [t4, ht96]
  have ht5 : t5.length = 16 := by simp [t5, ht96]
  have ht96_eq : tail96 = t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ t5)))) := by
    have e4 : t4 ++ t5 = tail96.drop 64 := by
      dsimp only [t4, t5]
      have hd : tail96.drop 80 = (tail96.drop 64).drop 16 := by rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    have e3 : t3 ++ (t4 ++ t5) = tail96.drop 48 := by
      rw [e4]; dsimp only [t3]
      have hd : tail96.drop 64 = (tail96.drop 48).drop 16 := by rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    have e2 : t2 ++ (t3 ++ (t4 ++ t5)) = tail96.drop 32 := by
      rw [e3]; dsimp only [t2]
      have hd : tail96.drop 48 = (tail96.drop 32).drop 16 := by rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    have e1 : t1 ++ (t2 ++ (t3 ++ (t4 ++ t5))) = tail96.drop 16 := by
      rw [e2]; dsimp only [t1]
      have hd : tail96.drop 32 = (tail96.drop 16).drop 16 := by rw [List.drop_drop]
      rw [hd, List.take_append_drop]
    rw [e1]; exact (List.take_append_drop 16 tail96).symm
  have hb104 : bufPtr.toNat + 104 ≤ 2 ^ 64 := by omega
  have hsplit_src96 : ptsTo (bufPtr + 8#64) .full tail96 =
      (ptsTo (bufPtr + 0x08#64) .full t0 ∗ ptsTo (bufPtr + 0x18#64) .full t1 ∗
        ptsTo (bufPtr + 0x28#64) .full t2 ∗ ptsTo (bufPtr + 0x38#64) .full t3 ∗
        ptsTo (bufPtr + 0x48#64) .full t4 ∗ ptsTo (bufPtr + 0x58#64) .full t5) := by
    conv_lhs => rw [ht96_eq]
    have s0 := ptsTo_append (addr := bufPtr + 0x08#64) (dq := .full) (bs1 := t0)
      (bs2 := t1 ++ (t2 ++ (t3 ++ (t4 ++ t5)))) (by simp only [List.length_append, ht0, ht1, ht2, ht3, ht4, ht5]; bv_omega)
    have s1 := ptsTo_append (addr := bufPtr + 0x18#64) (dq := .full) (bs1 := t1)
      (bs2 := t2 ++ (t3 ++ (t4 ++ t5))) (by simp only [List.length_append, ht1, ht2, ht3, ht4, ht5]; bv_omega)
    have s2 := ptsTo_append (addr := bufPtr + 0x28#64) (dq := .full) (bs1 := t2)
      (bs2 := t3 ++ (t4 ++ t5)) (by simp only [List.length_append, ht2, ht3, ht4, ht5]; bv_omega)
    have s3 := ptsTo_append (addr := bufPtr + 0x38#64) (dq := .full) (bs1 := t3)
      (bs2 := t4 ++ t5) (by simp only [List.length_append, ht3, ht4, ht5]; bv_omega)
    have s4 := ptsTo_append (addr := bufPtr + 0x48#64) (dq := .full) (bs1 := t4)
      (bs2 := t5) (by simp only [ht4, ht5]; bv_omega)
    rw [ht0, show (bufPtr + 0x08#64) + 16#64 = bufPtr + 0x18#64 by bv_omega] at s0
    rw [ht1, show (bufPtr + 0x18#64) + 16#64 = bufPtr + 0x28#64 by bv_omega] at s1
    rw [ht2, show (bufPtr + 0x28#64) + 16#64 = bufPtr + 0x38#64 by bv_omega] at s2
    rw [ht3, show (bufPtr + 0x38#64) + 16#64 = bufPtr + 0x48#64 by bv_omega] at s3
    rw [ht4, show (bufPtr + 0x48#64) + 16#64 = bufPtr + 0x58#64 by bv_omega] at s4
    rw [s0, s1, s2, s3, s4]
  have hmerge_190 :
      (ptsTo (spF + 0x198#64) .full t0 ∗ ptsTo (spF + 0x1a8#64) .full t1 ∗
        ptsTo (spF + 0x1b8#64) .full t2 ∗ ptsTo (spF + 0x1c8#64) .full t3 ∗
        ptsTo (spF + 0x1d8#64) .full t4 ∗ ptsTo (spF + 0x1e8#64) .full t5) =
      ptsTo ((spF + 0x190#64) + 8#64) .full tail96 := by
    rw [show (spF + 0x190#64) + 8#64 = spF + 0x198#64 by bv_omega]
    conv_rhs => rw [ht96_eq]
    have s0 := ptsTo_append (addr := spF + 0x198#64) (dq := .full) (bs1 := t0)
      (bs2 := t1 ++ (t2 ++ (t3 ++ (t4 ++ t5)))) (by simp only [List.length_append, ht0, ht1, ht2, ht3, ht4, ht5]; bv_omega)
    have s1 := ptsTo_append (addr := spF + 0x1a8#64) (dq := .full) (bs1 := t1)
      (bs2 := t2 ++ (t3 ++ (t4 ++ t5))) (by simp only [List.length_append, ht1, ht2, ht3, ht4, ht5]; bv_omega)
    have s2 := ptsTo_append (addr := spF + 0x1b8#64) (dq := .full) (bs1 := t2)
      (bs2 := t3 ++ (t4 ++ t5)) (by simp only [List.length_append, ht2, ht3, ht4, ht5]; bv_omega)
    have s3 := ptsTo_append (addr := spF + 0x1c8#64) (dq := .full) (bs1 := t3)
      (bs2 := t4 ++ t5) (by simp only [List.length_append, ht3, ht4, ht5]; bv_omega)
    have s4 := ptsTo_append (addr := spF + 0x1d8#64) (dq := .full) (bs1 := t4)
      (bs2 := t5) (by simp only [ht4, ht5]; bv_omega)
    rw [ht0, show (spF + 0x198#64) + 16#64 = spF + 0x1a8#64 by bv_omega] at s0
    rw [ht1, show (spF + 0x1a8#64) + 16#64 = spF + 0x1b8#64 by bv_omega] at s1
    rw [ht2, show (spF + 0x1b8#64) + 16#64 = spF + 0x1c8#64 by bv_omega] at s2
    rw [ht3, show (spF + 0x1c8#64) + 16#64 = spF + 0x1d8#64 by bv_omega] at s3
    rw [ht4, show (spF + 0x1d8#64) + 16#64 = spF + 0x1e8#64 by bv_omega] at s4
    rw [s0, s1, s2, s3, s4]
  let lenW := BitVec.ofNat 64 (k + 1)
  let p23 := spF + 0x500#64
  let p24 := spF + 0x190#64
  have hr0 : rb = { rb with sp := spF, x23 := p23, x24 := p24, x26 := lenW } := by
    rcases rb with ⟨⟩; dsimp only [p23, p24, lenW, k] at hsp hx23 hx24 hx26 ⊢
    rw [List.length_cons] at hx26; rw [hsp, hx23, hx24, hx26]
  sep_rw [Entails.of_eq hsplit_src96]
  rw [hr0]; dsimp only [p23, p24]
  sym_steps to 0xb58
  rw [leBytes128_word128_exact ht0, leBytes128_word128_exact ht1, leBytes128_word128_exact ht2,
      leBytes128_word128_exact ht3, leBytes128_word128_exact ht4, leBytes128_word128_exact ht5]
  let headBs := leBytes64 w0 ++ tail96
  have hhead_len : headBs.length = 104 := by simp [headBs, leBytes64, ht96]
  have hmerge_buf :
      (ptsToU64 bufPtr .full w0 ∗
        (ptsTo (bufPtr + 0x08#64) .full t0 ∗ ptsTo (bufPtr + 0x18#64) .full t1 ∗
          ptsTo (bufPtr + 0x28#64) .full t2 ∗ ptsTo (bufPtr + 0x38#64) .full t3 ∗
          ptsTo (bufPtr + 0x48#64) .full t4 ∗ ptsTo (bufPtr + 0x58#64) .full t5) ∗
        ptsTo (bufPtr + 104#64) .full restBs) =
      ptsTo bufPtr .full (headBs ++ restBs) := by
    rw [← hsplit_src96]; dsimp only [ptsToU64, headBs]
    have sa := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := leBytes64 w0)
      (bs2 := tail96) (by simp only [leBytes64, List.length_cons, List.length_nil, ht96]; omega)).symm
    have sb := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := leBytes64 w0 ++ tail96)
      (bs2 := restBs) (by simp only [List.length_append, leBytes64, List.length_cons, List.length_nil, ht96, hrestBs]; omega)).symm
    rw [show (leBytes64 w0).length = 8 from rfl] at sa
    rw [show (leBytes64 w0 ++ tail96).length = 104 by simp [leBytes64, ht96]] at sb
    rw [← sepConj_assoc, sa, sb]
  refine reaches_apply_sub (Entails.of_eq hmerge_buf) (by sep_frame; exact Entails.rfl) ?_
  have hx2_raw :
      0xffffffffffffff98#64 + lenW * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * k) := by
    change -104#64 + lenW * 104#64 = BitVec.ofNat 64 (104 * k)
    dsimp only [lenW]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : (-104#64 : BitVec 64).toNat = 2 ^ 64 - 104 := rfl
    rw [h1]; omega
  have hx2_tn : (BitVec.ofNat 64 (104 * k)).toNat = 104 * k := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hx2_raw]
  have hmm_pre :
      bufPtr = bufPtr + BitVec.ofNat 64 0 ∧
      bufPtr + 104#64 = bufPtr + BitVec.ofNat 64 104 ∧
      0 + (BitVec.ofNat 64 (104 * k)).toNat ≤ (headBs ++ restBs).length ∧
      104 + (BitVec.ofNat 64 (104 * k)).toNat ≤ (headBs ++ restBs).length ∧
      (BitVec.ofNat 64 (104 * k)).toNat < 2 ^ 63 ∧
      bufPtr.toNat + (headBs ++ restBs).length ≤ 2 ^ 64 := by
    rw [hx2_tn]
    refine ⟨by simp, rfl, ?_, ?_, by omega, ?_⟩ <;>
      simp only [List.length_append, hhead_len, hrestBs] <;> omega
  obtain ⟨_, _, _, _, _, _⟩ := hmm_pre
  sym_call (hrm_memmove_in_buf_ok bufPtr (headBs ++ restBs) 0 104 hpl hndef_mc hctx)
  have hcs := ‹CalleeSavedPreserved _ _›
  have hs_1 := simdCsEq_call hsimd hcs
  have hshift :
      Carbon.Pure.writeSlice (headBs ++ restBs) 0
        (Carbon.Pure.readSlice (headBs ++ restBs) 104 (104 * k)) =
      restBs ++ (headBs ++ restBs).drop (104 * k) := by
    have := writeSlice_shift_left headBs restBs
    rwa [hhead_len, hrestBs] at this
  rw [hx2_tn, hshift]
  let rem104 := (headBs ++ restBs).drop (104 * k)
  have hrem104 : rem104.length = 104 := by
    dsimp only [rem104]
    rw [List.length_drop, List.length_append, hhead_len, hrestBs]; omega
  have hsplit_post := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := restBs) (bs2 := rem104)
    (by simp only [hrestBs, hrem104]; omega)
  rw [hrestBs] at hsplit_post
  sep_rw [Entails.of_eq hsplit_post]
  have hpack_rest :
      ((ptsTo bufPtr .full restBs -∗ ProtoChainSliceOwn m.Block bufPtr .full rest) ∗
        ptsTo bufPtr .full restBs) ⊢
      ProtoChainSliceOwn m.Block bufPtr .full rest := sepImp_mp _ _
  refine reaches_apply_sub hpack_rest (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  have hs_1' := simdCsEq_upd hs_1 rfl
  refine Reaches.mono_pre ?_
    (trim_receiver_chains_drop_tail m pa sa stackCap hpl hctx hcode hrt hm spF bufPtr w0 cap
      ch0 rest tail96 t0 t1 t2 t3 t4 t5 rem104 rb0 rb rb1 hsp_al hsp_top hcap_stk h104lt hbbnd
      hk_chle hw0_ne ht0 ht1 ht2 ht3 ht4 ht5 hrem104 hmerge_190
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs_1')
  sep_frame

private theorem trim_receiver_chains_inner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF bufPtr : BitVec 64) (cap : Nat) (rb0 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap)
    (hvhdr : (spF + 0x38#64).toNat + 24 ≤ 2 ^ 64)
    (hcap63 : cap < 2 ^ 63) (h104lt : 104 * cap < 2 ^ 63)
    (hbnz : bufPtr ≠ 0#64) (hbal : bufPtr.toNat % 8 = 0)
    (hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    ∀ (steps : Nat) (ch0 : ProtoChainData) (rest : List ProtoChainData) (rb : MachineRegs),
      rest.length = steps + 5 →
      (ch0 :: rest).length ≤ cap →
      rb.sp = spF → rb.x23 = spF + 0x500#64 → rb.x24 = spF + 0x190#64 →
      rb.x26 = BitVec.ofNat 64 (ch0 :: rest).length → SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb10#64)
        (pl.atomAddr tryDecryptWithStateAtom.id + 0xba8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗
          ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x40#64) .full bufPtr ∗
          ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
          ProtoChainSliceOwn m.Block bufPtr .full (ch0 :: rest) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (ch0 :: rest).length))
            (104 * (cap - (ch0 :: rest).length)) ∗
          m.Block bufPtr (104 * cap) ∗
          ptsToUninit (spF + 0x190#64) 104 ∗
          ptsToUninit (spF + 0x500#64) 96 ∗
          m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
            rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x25 = rb.x25 ∧
            rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF stackCap ∗
          VecProtoChainOwn m.Block (spF + 0x38#64) .full (rest.drop steps) ∗
          ptsToUninit (spF + 0x190#64) 104 ∗
          ptsToUninit (spF + 0x500#64) 96 ∗
          m.Heap pa sa) := by
  intro steps
  induction steps with
  | zero =>
    intro ch0 rest rb hrest_len hchle hsp hx23 hx24 hx26 hsimd
    unfold ReachesAt
    have hstep := trim_receiver_chains_one_step m pa sa stackCap hpl hndef_mc hctx hcode hrt hm
      spF bufPtr cap ch0 rest rb0 rb hsp_al hsp_top hcap_stk hcap63 h104lt hbbnd hchle
      hsp hx23 hx24 hx26 hsimd
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hstep ?_
    sym_open_inv as ⟨rb1, h1_sp, h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, h1_25, h1_26, h1_28, h1_simd⟩
    rw [hrest_len] at h1_26
    have hr1 : rb1 = { rb1 with sp := spF, x26 := 5#64 } := by
      rcases rb1 with ⟨⟩; dsimp only at h1_sp h1_26 ⊢; rw [h1_sp, h1_26]
    rw [hr1]; sym_steps to 0xba8
    sym_bind_regs rbEnd
    have hpack_v :
        (ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x40#64) .full bufPtr ∗
          ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 rest.length) ∗
          ProtoChainSliceOwn m.Block bufPtr .full rest ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rest.length)) (104 * (cap - rest.length)) ∗
          m.Block bufPtr (104 * cap)) ⊢
        VecProtoChainOwn m.Block (spF + 0x38#64) .full (rest.drop 0) := by
      simp only [List.drop_zero]; dsimp only [VecProtoChainOwn]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      have hle5 : rest.length ≤ cap := by simp only [List.length_cons] at hchle; omega
      have hc_ne0 : cap ≠ 0 := by simp only [List.length_cons] at hchle; omega
      rw [pure_eq_emp ⟨hvhdr, hle5, hcap63, h104lt, hbnz, hbal, hbbnd⟩, emp_sepConj,
          show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
          show (spF + 0x38#64) + 16#64 = spF + 0x48#64 by bv_omega]
      simp only [hc_ne0, ↓reduceIte]; sep_frame
    refine Reaches.mono_pre (P' :=
        ctx ∗ regsOwn rbEnd ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full (rest.drop 0) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.trans (by sep_perm) hpack_v) ?_
    have hs_end := simdCsEq_upd h1_simd rfl
    sym_pack_post [rbEnd]
  | succ s ih =>
    intro ch0 rest rb hrest_len hchle hsp hx23 hx24 hx26 hsimd
    cases rest with
    | nil => simp at hrest_len
    | cons ch1 rest2 =>
      unfold ReachesAt
      have hstep := trim_receiver_chains_one_step m pa sa stackCap hpl hndef_mc hctx hcode hrt hm
        spF bufPtr cap ch0 (ch1 :: rest2) rb0 rb hsp_al hsp_top hcap_stk hcap63 h104lt hbbnd hchle
        hsp hx23 hx24 hx26 hsimd
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hstep ?_
      sym_open_inv as ⟨rb1, h1_sp, h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, h1_25, h1_26, h1_28, h1_simd⟩
      let k := (ch1 :: rest2).length
      have hk_ge6 : 6 ≤ k := by dsimp [k]; simp only [List.length_cons] at hrest_len ⊢; omega
      have hk_le : k ≤ cap := by simp only [List.length_cons] at hchle; exact Nat.le_of_succ_le hchle
      let kw := BitVec.ofNat 64 k
      have hr1 : rb1 = { rb1 with sp := spF, x26 := kw } := by
        rcases rb1 with ⟨⟩; dsimp only [kw, k] at h1_sp h1_26 ⊢; rw [h1_sp, h1_26]
      rw [hr1]; dsimp only [kw]; sym_steps to 0xba4; sym_branch hbhi
      · sym_bind_regs rbNext
        have hih := ih ch1 rest2 rbNext
          (by simp only [List.length_cons] at hrest_len; omega) hk_le
          rfl (by simpa [rbNext] using h1_23) (by simpa [rbNext] using h1_24)
          rfl (simdCsEq_upd h1_simd rfl)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rbEnd, he_sp, he_19, he_20, he_21, he_22, he_23, he_25, he_28, he_simd⟩
        rw [show (ch1 :: rest2).drop (s + 1) = rest2.drop s from rfl]
        have hx19' : rbEnd.x19 = rb.x19 := he_19.trans h1_19
        have hx20' : rbEnd.x20 = rb.x20 := he_20.trans h1_20
        have hx21' : rbEnd.x21 = rb.x21 := he_21.trans h1_21
        have hx22' : rbEnd.x22 = rb.x22 := he_22.trans h1_22
        have hx25' : rbEnd.x25 = rb.x25 := he_25.trans h1_25
        have hx28' : rbEnd.x28 = rb.x28 := he_28.trans h1_28
        sym_pack_post [rbEnd]
      · exfalso
        have htn : (BitVec.ofNat 64 k).toNat = k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_false_iff_not, BitVec.lt_def,
          htn, show (5#64 : BitVec 64).toNat = 5 from rfl] at hbhi
        omega

/-- Receiver-chain trim loop (`+0xb04..+0xba8`): trims `VecProtoChainOwn` at `spF + 0x38` from
`chs` down to `chs.drop (chs.length - 5)`. -/
theorem trim_receiver_chains_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF : BitVec 64) (chs : List ProtoChainData) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 0x560 ≤ 2 ^ 64)
    (hcap_stk : 48 + m.freeStackNeed ≤ stackCap)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x500#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 chs.length) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xb04#64)
      (pl.atomAddr tryDecryptWithStateAtom.id + 0xba8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x190#64) 104 ∗
        ptsToUninit (spF + 0x500#64) 96 ∗
        m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spF ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
          rb'.x22 = rb.x22 ∧ rb'.x23 = spF + 0x500#64 ∧ rb'.x25 = rb.x25 ∧
          rb'.x28 = rb.x28 ∧ SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full (chs.drop (chs.length - 5)) ∗
        ptsToUninit (spF + 0x190#64) 104 ∗
        ptsToUninit (spF + 0x500#64) 96 ∗
        m.Heap pa sa) := by
  unfold ReachesAt
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hvhdr, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩
  let lenW := BitVec.ofNat 64 chs.length
  let p23 := spF + 0x500#64
  have hr0 : rb = { rb with sp := spF, x23 := p23, x26 := lenW } := by
    rcases rb with ⟨⟩; dsimp only [p23, lenW] at hsp hx23 hx26 ⊢; rw [hsp, hx23, hx26]
  rw [hr0]; dsimp only [p23, lenW]; sym_steps to 0xb08; sym_branch hblo
  · have hle5 : chs.length ≤ 5 := by
      simp only [decide_eq_true_eq, BitVec.lt_def, show (6#64 : BitVec 64).toNat = 6 from rfl] at hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hblo; omega
    have hdrop0 : chs.length - 5 = 0 := by omega
    rw [hdrop0, List.drop_zero]
    sym_bind_regs rbEnd
    have hpack_v :
        (ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((spF + 0x38#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((spF + 0x38#64) + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
          (if cap = 0 then emp
           else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
             (if Dfrac.full = Dfrac.full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
                m.Block bufPtr (104 * cap)
              else emp))) ⊢
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs := by
      dsimp only [VecProtoChainOwn]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hvhdr, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩, emp_sepConj]
      exact Entails.rfl
    refine Reaches.mono_pre (P' :=
        ctx ∗ regsOwn rbEnd ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x500#64) 96 ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.trans (by sep_perm) hpack_v) ?_
    have hs_end := simdCsEq_upd hsimd rfl
    sym_pack_post [rbEnd]
  · have hge6 : 6 ≤ chs.length := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
        show (6#64 : BitVec 64).toNat = 6 from rfl] at hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hblo; exact hblo
    cases hchs : chs with
    | nil => rw [hchs] at hge6; simp at hge6
    | cons ch0 rest =>
      have hc_ne0 : cap ≠ 0 := by
        rw [hchs] at hge6 hchle; simp only [List.length_cons] at hge6 hchle; omega
      simp only [hc_ne0, ↓reduceIte]
      sym_steps to 0xb10
      sym_bind_regs rbIn
      let steps := rest.length - 5
      have hrest_eq : rest.length = steps + 5 := by
        rw [hchs] at hge6; simp only [List.length_cons] at hge6; dsimp [steps]; omega
      have hdrop_eq : (ch0 :: rest).drop ((ch0 :: rest).length - 5) = rest.drop steps := by
        have hlen_sub : (ch0 :: rest).length - 5 = steps + 1 := by
          simp only [List.length_cons, hrest_eq]; omega
        rw [hlen_sub]; rfl
      rw [hdrop_eq, show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
          show (spF + 0x38#64) + 16#64 = spF + 0x48#64 by bv_omega]
      have hinner := trim_receiver_chains_inner m pa sa stackCap hpl hndef_mc hctx hcode hrt hm
        spF bufPtr cap rb0 hsp_al hsp_top hcap_stk hvhdr hcap63 h104lt hbnz hbal hbbnd
        steps ch0 rest rbIn hrest_eq (by rwa [hchs] at hchle)
        rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hinner ?_
      sym_open_inv as ⟨rbEnd, he_sp, he_19, he_20, he_21, he_22, he_23, he_25, he_28, he_simd⟩
      dsimp only [rbIn] at he_19 he_20 he_21 he_22 he_25 he_28
      sym_pack_post [rbEnd]

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
