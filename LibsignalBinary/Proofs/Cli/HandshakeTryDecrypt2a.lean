/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import

/-!
# `try_decrypt_with_state<Coins>` Error Staging Bridges & Chain-Slice Helpers (`Cli.HandshakeTryDecrypt2a`)

Proves:
1. `hrm_memmove_in_buf_ok`: overlapping in-buffer `memmove` in `CliHrmLoadedCtx`.
2. `try_decrypt_err_from_2e8` (`+0x2e8..+0x3a8`) and `try_decrypt_err_from_2dc` (`+0x2dc..+0x3a8`):
   error staging bridges into `try_decrypt_err_cleanup`.
3. `reloc_protoChainSlice` and `protoChainOwn_word0_and_tail96`: chain-slice relocation and
   leading-word niche unpacker in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  emp ptsTo ptsToU64 ptsToUninit ptsToUninit_add regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right sepImp_intro sepImp_mp ptsTo_append ptsTo_nil
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memmoveAtom memmoveInBufSpec memmove_in_buf_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own VecProtoMessageKeyOwn OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_upd simdCsEq_v8_15
  RelocAt reloc_congr reloc_ptsTo reloc_pair reloc_vecU8 reloc_vecMk reloc_optChainKey reloc_protoChain
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_memcpy td_ctx_memmove
  leBytes128_word128_exact TryDecSavedGprs try_decrypt_err_cleanup
)

/-! ## 1. `memmove` Helper & Error Staging Bridges (`+0x2dc` / `+0x2e8` -> `+0x304`) -/

theorem hrm_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx (pers_pair (td_ctx_memmove hctx) (td_ctx_memcpy hctx))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hpl.sym_memmove hpl.sym_memcpy
      hndef_mc (hpl.no_veneers memmoveAtom.id 0x68))

set_option maxHeartbeats 400000 in
/-- Error staging bridge (`+0x2e8..+0x3a8`): assembles the 40-byte `SignalProtocolError` payload
(`b1 @ spF+0x2c0`, `w28`, `c16 @ spF+0x2b0`, `w8`) at `spF + 0x168..0x190` and enters
`try_decrypt_err_cleanup`. -/
theorem try_decrypt_err_from_2e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr w0 : BitVec 64)
    (tail40 : List (BitVec 8)) (chs : List ProtoChainData) (pqrBs : List (BitVec 8))
    (KeepPayload : SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx11 : rb.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx26 : rb.x26 = w0)
    (hw28 : leBytes32 (rb.x28.truncate 32) = (tail40.drop 16).take 4)
    (hw8 : leBytes32 (rb.x8.truncate 32) = tail40.drop 36)
    (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x2e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 0x38 ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x50#64) 0x98 ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full pqrBs ∗
        ptsToUninit (spF + 0x100#64) 0x1b0 ∗
        ptsTo (spF + 0x2b0#64) .full ((tail40.drop 20).take 16) ∗
        ptsTo (spF + 0x2c0#64) .full (tail40.take 16) ∗
        ptsToUninit (spF + 0x2d0#64) 0x2b0 ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)) := by
  intro spF innerNeed
  let b1 := tail40.take 16
  let m4 := (tail40.drop 16).take 4
  let c16 := (tail40.drop 20).take 16
  let e4 := tail40.drop 36
  have hb1 : b1.length = 16 := by simp [b1, ht40]
  have hm4 : m4.length = 4 := by simp [m4, ht40]
  have hc16 : c16.length = 16 := by simp [c16, ht40]
  have he4 : e4.length = 4 := by simp [e4, ht40]
  have hc20 : c16 ++ e4 = tail40.drop 20 := by
    dsimp only [c16, e4]
    have hd : tail40.drop 36 = (tail40.drop 20).drop 16 := by rw [List.drop_drop]
    rw [hd, List.take_append_drop]
  have hm24 : m4 ++ (c16 ++ e4) = tail40.drop 16 := by
    rw [hc20]; dsimp only [m4]
    have hd : tail40.drop 20 = (tail40.drop 16).drop 4 := by rw [List.drop_drop]
    rw [hd, List.take_append_drop]
  have ht40_eq : b1 ++ (m4 ++ (c16 ++ e4)) = tail40 := by
    rw [hm24]; exact List.take_append_drop 16 tail40
  let p11 := spF + 0x2c0#64
  let p20 := spF + 0x140#64
  let p25 := spF + 0x190#64
  have hr : rb = { rb with sp := spF, x11 := p11, x19 := sretPtr, x20 := p20, x25 := p25, x26 := w0 } := by
    rcases rb with ⟨⟩; dsimp only [p11, p20, p25] at hsp hx11 hx19 hx20 hx25 hx26 ⊢
    rw [hsp, hx11, hx19, hx20, hx25, hx26]
  change Reaches onExit _
    (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit spF 0x38 ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
      ptsToUninit (spF + 0x50#64) 0x98 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full pqrBs ∗
      ptsToUninit (spF + 0x100#64) 0x1b0 ∗
      ptsTo (spF + 0x2b0#64) .full c16 ∗ ptsTo (spF + 0x2c0#64) .full b1 ∗
      ptsToUninit (spF + 0x2d0#64) 0x2b0 ∗
      TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) _
  rw [hr]; dsimp only [p11, p20, p25]
  sym_steps to 0x304
  rw [leBytes128_word128_exact hb1, leBytes128_word128_exact hc16, hw28, hw8]
  have hmerge_t40 :
      (ptsTo (spF + 0x168#64) .full b1 ∗
        ptsTo (spF + 0x178#64) .full m4 ∗
        ptsTo (spF + 0x17c#64) .full c16 ∗
        ptsTo (spF + 0x18c#64) .full e4) =
      ptsTo (spF + 0x168#64) .full tail40 := by
    rw [← ht40_eq]
    have s1 := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := b1)
      (bs2 := m4 ++ (c16 ++ e4)) (by simp only [List.length_append, hb1, hm4, hc16, he4]; bv_omega)
    have s2 := ptsTo_append (addr := spF + 0x178#64) (dq := .full) (bs1 := m4)
      (bs2 := c16 ++ e4) (by simp only [List.length_append, hm4, hc16, he4]; bv_omega)
    have s3 := ptsTo_append (addr := spF + 0x17c#64) (dq := .full) (bs1 := c16)
      (bs2 := e4) (by simp only [hc16, he4]; bv_omega)
    rw [hb1, show (spF + 0x168#64) + 16#64 = spF + 0x178#64 by bv_omega] at s1
    rw [hm4, show (spF + 0x178#64) + 4#64 = spF + 0x17c#64 by bv_omega] at s2
    rw [hc16, show (spF + 0x17c#64) + 16#64 = spF + 0x18c#64 by bv_omega] at s3
    rw [s1, s2, s3]
  rw [show spF + BitVec.ofNat 64 (320 + 40) = spF + 0x168#64 by bv_omega,
      show (spF + 256#64) + 124#64 = spF + 0x17c#64 by bv_omega,
      show (spF + 0x17c#64) + 20#64 = spF + 0x190#64 by bv_omega,
      show (spF + 720#64) + 144#64 = spF + 0x360#64 by bv_omega]
  refine reaches_forget_ptsTo (spF + 0x2b0#64) 16 (by sep_frame; exact Entails.rfl) hc16
    (reaches_forget_ptsTo (spF + 0x2c0#64) 16 (by sep_frame; exact Entails.rfl) hb1
      (reaches_forget_ptsTo (spF + 0x340#64) 32 (by sep_frame; exact Entails.rfl)
        (by simp [hc16, hb1]) ?_))
  refine reaches_merge_uninit (spF + 0x190#64) 0x120 0x10 (by decide)
    (by rw [show (spF + 0x190#64) + 0x120#64 = spF + 0x2b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x190#64) 0x130 0x10 (by decide)
    (by rw [show (spF + 0x190#64) + 0x130#64 = spF + 0x2c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x190#64) 0x140 0x70 (by decide)
    (by rw [show (spF + 0x190#64) + 0x140#64 = spF + 0x2d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x190#64) 0x1b0 0x20 (by decide)
    (by rw [show (spF + 0x190#64) + 0x1b0#64 = spF + 0x340#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x190#64) 0x1d0 0x220 (by decide)
    (by rw [show (spF + 0x190#64) + 0x1d0#64 = spF + 0x360#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbE
  refine Reaches.mono_pre ?_
    (try_decrypt_err_cleanup m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
      chs pqrBs KeepPayload hsp_bound hsp_al hsret48 ht40 rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  dsimp only [m4, e4] at hmerge_t40
  rw [← hmerge_t40]
  sep_frame

/-- Error bridge (`+0x2dc..+0x3a8`) setting copy discriminant `speTagBaseWord + 20`
(`SignalProtocolError::InvalidState`) and entering `try_decrypt_err_from_2e8`. -/
theorem try_decrypt_err_from_2dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr : BitVec 64)
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (KeepPayload : SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx11 : rb.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x2dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x38 ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x50#64) 0x98 ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full pqrBs ∗
        ptsToUninit (spF + 0x100#64) 0x480 ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)) := by
  intro spF innerNeed
  let p11 := spF + 0x2c0#64
  let p20 := spF + 0x140#64
  let p25 := spF + 0x190#64
  have hr : rb = { rb with sp := spF, x11 := p11, x19 := sretPtr, x20 := p20, x25 := p25 } := by
    rcases rb with ⟨⟩; dsimp only [p11, p20, p25] at hsp hx11 hx19 hx20 hx25 ⊢
    rw [hsp, hx11, hx19, hx20, hx25]
  rw [hr]; dsimp only [p11, p20, p25]
  sym_steps to 0x2e8
  sym_bind_regs rb1
  have hsplit_u : ptsToUninit (spF + 0x100#64) 0x480 =
      (ptsToUninit (spF + 0x100#64) 0x1b0 ∗
        ptsToUninit (spF + 0x2b0#64) 16 ∗
        ptsToUninit (spF + 0x2c0#64) 16 ∗
        ptsToUninit (spF + 0x2d0#64) 0x2b0) := by
    have u1 := ptsToUninit_add (addr := spF + 0x100#64) (m := 0x1b0) (n := 0x2d0) (by decide)
    have u2 := ptsToUninit_add (addr := spF + 0x2b0#64) (m := 16) (n := 0x2c0) (by decide)
    have u3 := ptsToUninit_add (addr := spF + 0x2c0#64) (m := 16) (n := 0x2b0) (by decide)
    rw [show (spF + 0x100#64) + BitVec.ofNat 64 0x1b0 = spF + 0x2b0#64 by bv_omega] at u1
    rw [show (spF + 0x2b0#64) + BitVec.ofNat 64 16 = spF + 0x2c0#64 by bv_omega] at u2
    rw [show (spF + 0x2c0#64) + BitVec.ofNat 64 16 = spF + 0x2d0#64 by bv_omega] at u3
    rw [show (0x480 : Nat) = 0x1b0 + 0x2d0 from rfl, u1,
        show (0x2d0 : Nat) = 16 + 0x2c0 from rfl, u2,
        show (0x2c0 : Nat) = 16 + 0x2b0 from rfl, u3]
  sep_rw [Entails.of_eq hsplit_u]
  refine reaches_mat_uninit (spF + 0x2b0#64) 16 (by sep_frame; exact Entails.rfl) fun b2b0 hb2b0 => ?_
  refine reaches_mat_uninit (spF + 0x2c0#64) 16 (by sep_frame; exact Entails.rfl) fun b2c0 hb2c0 => ?_
  let m4 := leBytes32 (rb1.x28.truncate 32)
  let e4 := leBytes32 (rb1.x8.truncate 32)
  let tail40 := b2c0 ++ (m4 ++ (b2b0 ++ e4))
  have ht40 : tail40.length = 40 := by simp [tail40, m4, e4, hb2b0, hb2c0, leBytes32]
  have htake16 : tail40.take 16 = b2c0 := by
    dsimp only [tail40]; rw [List.take_append_of_le_length (by omega), ← hb2c0, List.take_length]
  have hdrop16 : tail40.drop 16 = m4 ++ (b2b0 ++ e4) := by
    dsimp only [tail40]; rw [List.drop_append_of_le_length (by omega), ← hb2c0, List.drop_length, List.nil_append]
  have hm4_eq : (tail40.drop 16).take 4 = m4 := by
    rw [hdrop16, List.take_append_of_le_length (by simp [m4, leBytes32])]
    simp [m4, leBytes32]
  have hdrop20 : tail40.drop 20 = b2b0 ++ e4 := by
    have hd : tail40.drop 20 = (tail40.drop 16).drop 4 := by rw [List.drop_drop]
    rw [hd, hdrop16, List.drop_append_of_le_length (by simp [m4, leBytes32])]
    simp [m4, leBytes32]
  have hc16_eq : (tail40.drop 20).take 16 = b2b0 := by
    rw [hdrop20, List.take_append_of_le_length (by omega), ← hb2b0, List.take_length]
  have he4_eq : tail40.drop 36 = e4 := by
    have hd : tail40.drop 36 = (tail40.drop 20).drop 16 := by rw [List.drop_drop]
    rw [hd, hdrop20, List.drop_append_of_le_length (by omega), ← hb2b0, List.drop_length, List.nil_append]
  let w20 : BitVec 64 := 0x8000000000000014#64
  have hwand : emp ⊢
      ((ptsToU64 sretPtr .full w20 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) := by
    refine sepImp_intro ?_; rw [emp_sepConj]
    refine Entails.trans ?_
      (sepExists_intro (fun r => SignalProtocolErrorValOwn m.Block sretPtr .full r) (.copy 20 tail40))
    dsimp only [SignalProtocolErrorValOwn]
    have htag20 : isSpeCopyTag 20 = true := by decide
    have hw_eq : speTagBaseWord + BitVec.ofNat 64 20 = w20 := by decide
    rw [pure_eq_emp ⟨hsret48, htag20, ht40⟩, emp_sepConj, hw_eq]; exact Entails.rfl
  rw [← htake16, ← hc16_eq]
  refine Reaches.mono_pre (P' :=
      ctx ∗ regsOwn rb1 ∗ StackBelow spF innerNeed ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w20 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit spF 0x38 ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
      ptsToUninit (spF + 0x50#64) 0x98 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full pqrBs ∗
      ptsToUninit (spF + 0x100#64) 0x1b0 ∗
      ptsTo (spF + 0x2b0#64) .full ((tail40.drop 20).take 16) ∗
      ptsTo (spF + 0x2c0#64) .full (tail40.take 16) ∗
      ptsToUninit (spF + 0x2d0#64) 0x2b0 ∗
      TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
    (by
      have hp : ctx = (ctx ∗ emp) := (sepConj_emp ctx).symm
      conv_lhs => rw [hp]
      sep_rw [hwand]; sep_frame) ?_
  exact try_decrypt_err_from_2e8 m pops pa sa hpl hctx hcode hrt hm rb0 rb1 sretPtr w20 tail40
    chs pqrBs KeepPayload hsp_bound hsp_al hsret48 ht40 rfl rfl rfl rfl rfl rfl
    hm4_eq.symm he4_eq.symm (simdCsEq_upd hsimd rfl)

/-! ## 2. `ProtoChainSliceOwn` Relocation & Head-Word Unpacker -/

theorem reloc_protoChainSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (chs : List ProtoChainData),
      RelocAt (fun p => ProtoChainSliceOwn block p dq chs) dq (104 * chs.length)
  | [] => by
    have h0 := reloc_ptsTo dq []
    simp only [List.length_nil] at h0
    refine reloc_congr (fun p => ?_) h0
    simp [ProtoChainSliceOwn, ptsTo_nil]
  | ch :: rest => by
    have hpair := reloc_pair (reloc_protoChain block dq ch) (reloc_protoChainSlice block dq rest)
    rw [show 104 + 104 * rest.length = 104 * (ch :: rest).length by
      simp only [List.length_cons]; omega] at hpair
    exact reloc_congr (fun _ => rfl) hpair

/-- Unpacks `ProtoChainOwn block src .full ch` into its leading capacity word `w0`
(`w0 ≠ -1`, ruling out the `Vec::remove` niche panic at `+0xb68`) and 96-byte tail `tail96`, plus
a wand re-packing `ProtoChainOwn block dst .full ch`. -/
theorem protoChainOwn_word0_and_tail96 {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {ch : ProtoChainData} (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ProtoChainOwn block src .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (tail96 : List (BitVec 8)),
        ⌜tail96.length = 96 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
        ptsToU64 src .full w0 ∗
        ptsTo (src + 8#64) .full tail96 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail96) -∗
          ProtoChainOwn block dst .full ch) := by
  dsimp only [ProtoChainOwn]
  refine pure_sepConj_elim_left fun hsrc104 => ?_
  conv_lhs => enter [1]; dsimp only [RustVecU8Own]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  have hp0 : ∀ (P1 R1 : SepProp) (φ : Prop),
      ((⌜φ⌝ ∗ P1) ∗ R1) = (⌜φ⌝ ∗ (P1 ∗ R1)) := by intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨_, hle, hcap63, hbnz, hbbnd⟩ => ?_
  have hw_ne : BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by bv_omega
  let hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)
  have h16_pair :
      (ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) =
      ptsTo (src + 8#64) .full hdr16 := by
    rw [show src + 16#64 = (src + 8#64) + 8#64 by bv_omega]
    exact ptsToU64_pair_eq (src + 8#64) bufPtr (BitVec.ofNat 64 ch.senderRatchetKey.length)
  have h16_dst :
      ptsTo (dst + 8#64) .full hdr16 =
      (ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) := by
    rw [show dst + 16#64 = (dst + 8#64) + 8#64 by bv_omega]
    exact (ptsToU64_pair_eq (dst + 8#64) bufPtr (BitVec.ofNat 64 ch.senderRatchetKey.length)).symm
  have hr16 := reloc_ptsTo .full hdr16
  rw [show hdr16.length = 16 from rfl] at hr16
  have hr80 := reloc_pair (reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
    (reloc_pair (reloc_vecMk block .full ch.messageKeys) (reloc_optChainKey block .full ch.chainKey))
  have hr96 := reloc_pair hr16 hr80 (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr96
  have heq80 : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (RustVecU8Own block ((p + 8#64) + 16#64) .full ch.senderRatchetKeyPrivate ∗
          (VecProtoMessageKeyOwn block (((p + 8#64) + 16#64) + 24#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn block ((((p + 8#64) + 16#64) + 24#64) + 24#64) .full ch.chainKey))) =
      (ptsTo (p + 8#64) .full hdr16 ∗
        RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) := by
    intro p
    rw [show (p + 8#64) + 16#64 = p + 24#64 by bv_omega,
        show (p + 24#64) + 24#64 = p + 48#64 by bv_omega,
        show (p + 48#64) + 24#64 = p + 72#64 by bv_omega]
  rw [heq80 src, heq80 dst] at hr96
  let BackSrk : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full ch.senderRatchetKey ∗
      (if Dfrac.full = Dfrac.full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 ch.senderRatchetKey.length)
           (cap - ch.senderRatchetKey.length) ∗ block bufPtr cap
       else emp)
  have hperm_in :
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ BackSrk) ∗
        RustVecU8Own block (src + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (src + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (src + 72#64) .full ch.chainKey) =
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ BackSrk ∗
        (ptsTo (src + 8#64) .full hdr16 ∗
          RustVecU8Own block (src + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn block (src + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn block (src + 72#64) .full ch.chainKey)) := by
    rw [← h16_pair]; sep_perm
  rw [hperm_in]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hr96)) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun tail96 => ?_
  have hp_pure : ∀ (A B R : SepProp) (φ : Prop),
      (A ∗ B ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ R)) := by intros; sep_perm
  rw [hp_pure]; refine pure_sepConj_elim_left fun ht96 => ?_
  refine Entails.trans ?_
    (sepExists_intro (fun w0 => ∃ₛ t96 : List (BitVec 8),
      ⌜t96.length = 96 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
      ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full t96 ∗
      ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full t96) -∗
        ProtoChainOwn block dst .full ch)) (BitVec.ofNat 64 cap))
  refine Entails.trans ?_
    (sepExists_intro (fun t96 =>
      ⌜t96.length = 96 ∧ BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64⌝ ∗
      ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full t96 ∗
      ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full t96) -∗
        ProtoChainOwn block dst .full ch)) tail96)
  rw [pure_eq_emp ⟨ht96, hw_ne⟩, emp_sepConj]
  have hp_mid : ∀ (W0 Bk T96 Wand : SepProp),
      (W0 ∗ Bk ∗ (T96 ∗ Wand)) = (W0 ∗ T96 ∗ (Bk ∗ Wand)) := by intros; sep_perm
  rw [hp_mid]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp_apply : ∀ (Bk Wand W0 T96 : SepProp),
      ((Bk ∗ Wand) ∗ (W0 ∗ T96)) = (W0 ∗ Bk ∗ (Wand ∗ T96)) := by intros; sep_perm
  rw [hp_apply]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
  rw [h16_dst]
  dsimp only [ProtoChainOwn]
  rw [pure_eq_emp hdst, emp_sepConj]
  have hdst24 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  have hp_out :
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ BackSrk ∗
        ((ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
          RustVecU8Own block (dst + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn block (dst + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn block (dst + 72#64) .full ch.chainKey)) =
      ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ BackSrk) ∗
        RustVecU8Own block (dst + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (dst + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (dst + 72#64) .full ch.chainKey) := by sep_perm
  rw [hp_out]
  refine sepConj_mono_left _ ?_
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hdst24, hle, hcap63, hbnz, hbbnd⟩, emp_sepConj]; exact Entails.rfl

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a
