/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# SPQR `prost::encoding::varint::encode_varint` Pre-Reserved (`Cli.SpqrSendVarint`)

Delegates shared LEB128/buffer-splitting helpers to `LibsignalBinary.Proofs.Spqr.ProtoVarint*` and
proves the `0-sorry` pre-reserved `AbiCallOk` contract `ratchet_encode_varint_cap_atom_ok`
(`prostEncodeVarintCapSpec`) for `ratchetEncodeVarintAtom` (`247i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx ratchetEncodeVarintAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv_shr_shr shr7_lt_80_iff shr14_lt_80_iff shr_lt_80_iff_next_zero shr56_lt_80_iff_msb_false
  cont_w0_eq cont_w32_shr_eq lsr64_ubfm_eq cont_x64_shr_eq byte9_msb_true_eq shr63_of_msb_true
  encodeVarint_1 encodeVarint_step encodeVarint_term hs_4000_iff hs_200000_iff rem_pos
  store_byte_merge swap_past_ctx_regs EncVarintSavedRegs encVarintSavedRegs_step
  EncVarintStackFrame
)

/-! ## 1. `AbiSpec` Contract & Delegated Buffer/LEB128 Helpers -/

/-- Pre-reserved `encode_varint(val @ x0, vecPtr @ x1)` (`0` heap allocations). -/
@[expose] def prostEncodeVarintCapSpec (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)

@[simp] theorem prostEncodeVarintCapSpec_frameX16 (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) :
    (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostEncodeVarintCapSpec_frameX30 (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) :
    (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.reaches_pull_exists_4 hk

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.uninit_split_at bufPtr used k cap hle hbd

theorem ptsTo_append_at (bufPtr : BitVec 64) (bs extra : List (BitVec 8))
    (hbd : bufPtr.toNat + (bs.length + extra.length) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full extra) =
      ptsTo bufPtr .full (bs ++ extra) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ptsTo_append_at bufPtr bs extra hbd

theorem encodeVarint_len_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.encodeVarint_len_pos v

theorem bv64_cap_ne_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = true → False :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.bv64_cap_ne_len hlt hcap

theorem bv64_ofNat_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.bv64_ofNat_add_one hn

/-! ## 2. Pre-Reserved `ratchetEncodeVarintAtom` (`ratchet_encode_varint_cap_atom_ok`) -/

private abbrev CapPost (vecPtr bufPtr : BitVec 64) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap outFull

private theorem cap_at_364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (bVal vecPtr bufPtr : BitVec 64) (cap used : Nat)
    (bs pref out : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (_hfit : bs.length + out.length ≤ cap) (hlen : used + 1 ≤ cap)
    (hp_len : (bs ++ pref).length = used) (henc : out = pref ++ [bVal.truncate 8])
    (hctx : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = bVal) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap) :
    Reaches onExit (pl.atomAddr ratchetEncodeVarintAtom.id + 0x364#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 used) ∗
        ptsTo bufPtr .full (bs ++ pref) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used))
      (CapPost vecPtr bufPtr cap (bs ++ out) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := bVal, x1 := vecPtr, x8 := BitVec.ofNat 64 used, x9 := BitVec.ofNat 64 cap,
      sp := rb.sp - 48#64 } by
    cases rCur; dsimp at hx0 hx1 hx8 hx9 hsp_r; subst hx0 hx1 hx8 hx9 hsp_r; rfl]
  have hc0 : cap ≠ 0 := by omega
  have hout_sum : bs.length + out.length = used + 1 := by
    have : (bs ++ out).length = used + 1 := by rw [henc, ← List.append_assoc, List.length_append, hp_len]; rfl
    rw [← List.length_append, this]
  have hcs_cur := hs.2
  sym_steps; sym_branch hcap
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap
  · rw [uninit_split_at bufPtr used 1 cap hlen hbufBd]
    sym_steps
    rw [bv64_ofNat_add_one (by omega : used + 1 < 2 ^ 64)]
    sym_stack_free; sym_ret
    unfold SpqrByteVecCapOwn
    simp only [hc0, ↓reduceIte, List.length_append]
    rw [hout_sum, henc, ← List.append_assoc, ← hp_len]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ pref) (bVal.truncate 8) (by rw [hp_len]; omega))]
    rw [hp_len]; sep_frame

set_option hygiene false in
local macro "finish_varint_364" bVal:term "," used:term "," pref:term ","
    hlen:ident "," hplen:ident "," henc:ident "," hsCur:term : tactic => `(tactic| (
  sym_steps to 0x364
  apply reaches_perm_from_2nd
  · refine cap_at_364 $bVal vecPtr bufPtr cap $used bs $pref (encodeVarint val) rb
      hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hfit $hlen $hplen $henc hctx ?_ ?_ ?_ ?_ ?_
    · exact encVarintSavedRegs_step $hsCur
    all_goals rfl
  · dsimp only [EncVarintStackFrame]; sep_perm))

set_option hygiene false in
local macro "store_varint_cont" used:term "," prevP:ident "," hprevLen:ident ","
    contRw:term "," byteExpr:term : tactic => `(tactic| (
  sym_steps; sym_branch hcap_i
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap_i
  rw [uninit_split_at bufPtr $used 1 cap (by omega) hbufBd]; sym_steps
  try rw [lsr64_ubfm_eq]
  rw [$contRw:term, bv64_ofNat_add_one (by omega : $used + 1 < 2 ^ 64), ← $hprevLen:term]
  sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ $prevP) $byteExpr (by rw [$hprevLen:term]; omega))]
  rw [$hprevLen:term, List.append_assoc]))

private theorem cap_at_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs p4 : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hp4_only : p4.length = 4) (hp4_len : (bs ++ p4).length = bs.length + 4)
    (henc5 : encodeVarint val =
      p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35))
    (hctx : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = val) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 (bs.length + 4)) (hx9 : rCur.x9 = BitVec.ofNat 64 cap)
    (hx10 : rCur.x10 = bufPtr) (hx11 : rCur.x11 = val >>> 35) (hx12 : rCur.x12 = val >>> 28) :
    Reaches onExit (pl.atomAddr ratchetEncodeVarintAtom.id + 0x1bc#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 4)) ∗
        ptsTo bufPtr .full (bs ++ p4) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 4)) (cap - (bs.length + 4)))
      (CapPost vecPtr bufPtr cap (bs ++ encodeVarint val) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 (bs.length + 4), x9 := BitVec.ofNat 64 cap,
      x10 := bufPtr, x11 := val >>> 35, x12 := val >>> 28, sp := rb.sp - 48#64 } by
    cases rCur; dsimp at hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp_r
    subst hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp_r; rfl]
  have hlen5 : bs.length + 6 ≤ cap := by
    have := rem_pos 5 (val >>> 35); rw [henc5, List.length_append, List.length_cons, hp4_only] at hfit; omega
  store_varint_cont (bs.length + 4), p4, hp4_len, cont_x64_shr_eq val 28, ((val >>> 28).truncate 8 ||| 0x80#8)
  let p5 := p4 ++ [(val >>> 28).truncate 8 ||| 0x80#8]
  have hp5_only : p5.length = 5 := by simp [p5, hp4_only]
  have hp5_len : (bs ++ p5).length = bs.length + 5 := by rw [List.length_append, hp5_only]
  sym_branch hbr6; swap
  · have henc : encodeVarint val = p5 ++ [(val >>> 35).truncate 8] := by
      rw [henc5, encodeVarint_term ((shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr6))]; simp [p5]
    finish_varint_364 (val >>> 35), (bs.length + 5), p5, hlen5, hp5_len, henc, hs
  · have henc6 : encodeVarint val = p5 ++ ((val >>> 35).truncate 8 ||| 0x80#8) :: encodeVarintAux 4 (val >>> 42) := by
      rw [henc5, encodeVarint_step (mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr6)), bv_shr_shr val 35 7]; simp [p5]
    have hlen6 : bs.length + 7 ≤ cap := by
      have := rem_pos 4 (val >>> 42); rw [henc6, List.length_append, List.length_cons, hp5_only] at hfit; omega
    store_varint_cont (bs.length + 5), p5, hp5_len, cont_x64_shr_eq val 35, ((val >>> 35).truncate 8 ||| 0x80#8)
    let p6 := p5 ++ [(val >>> 35).truncate 8 ||| 0x80#8]
    have hp6_only : p6.length = 6 := by simp [p6, hp5_only]
    have hp6_len : (bs ++ p6).length = bs.length + 6 := by rw [List.length_append, hp6_only]
    sym_branch hbr7; swap
    · have henc : encodeVarint val = p6 ++ [(val >>> 42).truncate 8] := by
        rw [henc6, encodeVarint_term ((shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr7))]; simp [p6]
      finish_varint_364 (val >>> 42), (bs.length + 6), p6, hlen6, hp6_len, henc, hs
    · have henc7 : encodeVarint val = p6 ++ ((val >>> 42).truncate 8 ||| 0x80#8) :: encodeVarintAux 3 (val >>> 49) := by
        rw [henc6, encodeVarint_step (mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr7)), bv_shr_shr val 42 7]; simp [p6]
      have hlen7 : bs.length + 8 ≤ cap := by
        have := rem_pos 3 (val >>> 49); rw [henc7, List.length_append, List.length_cons, hp6_only] at hfit; omega
      store_varint_cont (bs.length + 6), p6, hp6_len, cont_x64_shr_eq val 42, ((val >>> 42).truncate 8 ||| 0x80#8)
      let p7 := p6 ++ [(val >>> 42).truncate 8 ||| 0x80#8]
      have hp7_only : p7.length = 7 := by simp [p7, hp6_only]
      have hp7_len : (bs ++ p7).length = bs.length + 7 := by rw [List.length_append, hp7_only]
      sym_branch hbr8
      · have henc : encodeVarint val = p7 ++ [(val >>> 49).truncate 8] := by
          rw [henc7, encodeVarint_term ((shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr8))]; simp [p7]
        finish_varint_364 (val >>> 49), (bs.length + 7), p7, hlen7, hp7_len, henc, hs
      · have henc8 : encodeVarint val = p7 ++ ((val >>> 49).truncate 8 ||| 0x80#8) :: encodeVarintAux 2 (val >>> 56) := by
          rw [henc7, encodeVarint_step (mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr8)), bv_shr_shr val 49 7]; simp [p7]
        have hlen8 : bs.length + 9 ≤ cap := by
          have := rem_pos 2 (val >>> 56); rw [henc8, List.length_append, List.length_cons, hp7_only] at hfit; omega
        store_varint_cont (bs.length + 7), p7, hp7_len, cont_x64_shr_eq val 49, ((val >>> 49).truncate 8 ||| 0x80#8)
        let p8 := p7 ++ [(val >>> 49).truncate 8 ||| 0x80#8]
        have hp8_only : p8.length = 8 := by simp [p8, hp7_only]
        have hp8_len : (bs ++ p8).length = bs.length + 8 := by rw [List.length_append, hp8_only]
        sym_branch hbr9; swap
        · have henc : encodeVarint val = p8 ++ [(val >>> 56).truncate 8] := by
            rw [henc8, encodeVarint_term ((shr56_lt_80_iff_msb_false val).mpr (by simpa using hbr9))]; simp [p8]
          finish_varint_364 (val >>> 56), (bs.length + 8), p8, hlen8, hp8_len, henc, hs
        · have hmsb_t : val.getLsbD 63 = true := by simpa using hbr9
          have hv8_nlt : ¬ (val >>> 56) < 0x80#64 := fun hlt => by
            have hf := (shr56_lt_80_iff_msb_false val).mp hlt; rw [hmsb_t] at hf; cases hf
          have henc : encodeVarint val = p8 ++ [(val >>> 56).truncate 8 ||| 0x80#8, 1#8] := by
            rw [henc8, encodeVarint_step hv8_nlt, bv_shr_shr val 56 7, shr63_of_msb_true val hmsb_t,
                encodeVarint_term (by decide : (1#64 : BitVec 64) < 0x80#64)]; simp [p8]
          have hlen9 : bs.length + 10 ≤ cap := by
            rw [henc, List.length_append, hp8_only] at hfit
            have : [(val >>> 56).truncate 8 ||| 0x80#8, 1#8].length = 2 := rfl; omega
          sym_steps; sym_branch hcap9
          · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap9
          · rw [uninit_split_at bufPtr (bs.length + 8) 1 cap (by omega) hbufBd]
            sym_steps to 0x364
            rw [byte9_msb_true_eq val hmsb_t, bv64_ofNat_add_one (by omega : (bs.length + 8) + 1 < 2 ^ 64), ← hp8_len]
            sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p8) ((val >>> 56).truncate 8 ||| 0x80#8) (by rw [hp8_len]; omega))]
            rw [hp8_len, List.append_assoc, swap_past_ctx_regs]
            let p9 := p8 ++ [(val >>> 56).truncate 8 ||| 0x80#8]
            have hp9_len : (bs ++ p9).length = bs.length + 9 := by simp [p9, hp8_only]
            have henc9 : encodeVarint val = p9 ++ [(1#64 : BitVec 64).truncate 8] := by rw [henc]; simp [p9]
            apply reaches_perm_from_2nd
            · refine cap_at_364 1#64 vecPtr bufPtr cap (bs.length + 9) bs p9 (encodeVarint val) rb
                hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hfit hlen9 hp9_len henc9 hctx ?_ ?_ ?_ ?_ ?_
              · exact encVarintSavedRegs_step hs
              all_goals rfl
            · dsimp only [EncVarintStackFrame]; sep_perm

/-- Core `CodeAtomLoaded` contract for `ratchetEncodeVarintAtom` (`247i`). -/
theorem ratchet_encode_varint_cap_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr ratchetEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [prostEncodeVarintCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfit⟩ => ?_
  conv => arg 3; unfold SpqrByteVecCapOwn
  refine reaches_pull_pure_4 fun ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩ => ?_
  have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
  have hcap_ne0 : cap ≠ 0 := by omega
  conv => arg 3; simp only [hcap_ne0, ↓reduceIte]
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := val, x1 := vecPtr } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  sym_stack_alloc 48; sym_steps
  have hs0 : EncVarintSavedRegs rb { rb with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 bs.length, x9 := BitVec.ofNat 64 cap,
      x29 := rb.sp - 48#64 + 16#64, sp := rb.sp - 48#64,
      pstate := Carbon.subPState val 128#64 } := ⟨rfl, {}⟩
  sym_branch hbr1
  · have henc : encodeVarint val = [] ++ [val.truncate 8] := encodeVarint_1 (by simpa using hbr1)
    have hlen1 : bs.length + 1 ≤ cap := by rw [henc] at hfit; simpa using hfit
    rw [show ptsTo bufPtr .full bs = ptsTo bufPtr .full (bs ++ []) by rw [List.append_nil]]
    apply reaches_perm_from_2nd
    · refine cap_at_364 val vecPtr bufPtr cap bs.length bs [] (encodeVarint val) rb
        hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hfit hlen1 (by simp) henc hctx hs0 rfl rfl rfl rfl
    · dsimp only [EncVarintStackFrame]; sep_perm
  · have henc1 : encodeVarint val = (val.truncate 8 ||| 0x80#8) :: encodeVarintAux 9 (val >>> 7) := by
      unfold encodeVarint; exact encodeVarint_step (by simpa using hbr1)
    have hlen1 : bs.length + 2 ≤ cap := by
      have := rem_pos 9 (val >>> 7); rw [henc1, List.length_cons] at hfit; omega
    sym_steps; sym_branch hcap1
    · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap1
    · rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]; sym_steps
      rw [cont_w0_eq val, bv64_ofNat_add_one (by omega : bs.length + 1 < 2 ^ 64)]
      sep_rw [Entails.of_eq (store_byte_merge bufPtr bs (val.truncate 8 ||| 0x80#8) (by omega))]
      let p1 := [val.truncate 8 ||| 0x80#8]
      have hp1_len : (bs ++ p1).length = bs.length + 1 := by simp [p1]
      sym_branch hbr2; swap
      · have henc : encodeVarint val = p1 ++ [(val >>> 7).truncate 8] := by
          rw [henc1, encodeVarint_term ((shr7_lt_80_iff val).mpr (by simpa using hbr2))]; rfl
        finish_varint_364 (val >>> 7), (bs.length + 1), p1, hlen1, hp1_len, henc, hs0
      · have henc2 : encodeVarint val = p1 ++ ((val >>> 7).truncate 8 ||| 0x80#8) :: encodeVarintAux 8 (val >>> 14) := by
          rw [henc1, encodeVarint_step ((hs_4000_iff val).mp (by simpa using hbr2)), bv_shr_shr val 7 7]; rfl
        have hlen2 : bs.length + 3 ≤ cap := by
          have := rem_pos 8 (val >>> 14); simp only [henc2, p1, List.length_append, List.length_cons, List.length_nil] at hfit; omega
        store_varint_cont (bs.length + 1), p1, hp1_len, cont_w32_shr_eq val 7 (by decide), ((val >>> 7).truncate 8 ||| 0x80#8)
        let p2 := p1 ++ [(val >>> 7).truncate 8 ||| 0x80#8]
        have hp2_len : (bs ++ p2).length = bs.length + 2 := by simp [p2, p1]
        sym_branch hbr3; swap
        · have henc : encodeVarint val = p2 ++ [(val >>> 14).truncate 8] := by
            rw [henc2, encodeVarint_term ((shr14_lt_80_iff val).mpr (by simpa using hbr3))]; rfl
          finish_varint_364 (val >>> 14), (bs.length + 2), p2, hlen2, hp2_len, henc, hs0
        · have henc3 : encodeVarint val = p2 ++ ((val >>> 14).truncate 8 ||| 0x80#8) :: encodeVarintAux 7 (val >>> 21) := by
            rw [henc2, encodeVarint_step ((hs_200000_iff val).mp (by simpa using hbr3)), bv_shr_shr val 14 7]; simp [p2, p1]
          have hlen3 : bs.length + 4 ≤ cap := by
            have := rem_pos 7 (val >>> 21); simp only [henc3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit; omega
          store_varint_cont (bs.length + 2), p2, hp2_len, cont_w32_shr_eq val 14 (by decide), ((val >>> 14).truncate 8 ||| 0x80#8)
          let p3 := p2 ++ [(val >>> 14).truncate 8 ||| 0x80#8]
          have hp3_len : (bs ++ p3).length = bs.length + 3 := by simp [p3, p2, p1]
          sym_branch hbr4; swap
          · have henc : encodeVarint val = p3 ++ [(val >>> 21).truncate 8] := by
              rw [henc3, encodeVarint_term ((shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr4))]; simp [p3]
            finish_varint_364 (val >>> 21), (bs.length + 3), p3, hlen3, hp3_len, henc, hs0
          · have henc4 : encodeVarint val = p3 ++ ((val >>> 21).truncate 8 ||| 0x80#8) :: encodeVarintAux 6 (val >>> 28) := by
              rw [henc3, encodeVarint_step (mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr4)), bv_shr_shr val 21 7]; simp [p3]
            have hlen4 : bs.length + 5 ≤ cap := by
              have := rem_pos 6 (val >>> 28); simp only [henc4, p3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit; omega
            store_varint_cont (bs.length + 3), p3, hp3_len, cont_w32_shr_eq val 21 (by decide), ((val >>> 21).truncate 8 ||| 0x80#8)
            let p4 := p3 ++ [(val >>> 21).truncate 8 ||| 0x80#8]
            have hp4_only : p4.length = 4 := rfl
            have hp4_len : (bs ++ p4).length = bs.length + 4 := by rw [List.length_append, hp4_only]
            sym_branch hbr5; swap
            · have henc : encodeVarint val = p4 ++ [(val >>> 28).truncate 8] := by
                rw [henc4, encodeVarint_term ((shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr5))]; simp [p4]
              finish_varint_364 (val >>> 28), (bs.length + 4), p4, hlen4, hp4_len, henc, hs0
            · have henc5 : encodeVarint val = p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35) := by
                rw [henc4, encodeVarint_step (mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr5)), bv_shr_shr val 28 7]; simp [p4]
              apply reaches_perm_from_2nd
              · refine cap_at_1bc val vecPtr bufPtr cap bs p4 rb
                  hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hfit hp4_only hp4_len henc5 hctx
                  (encVarintSavedRegs_step hs0) rfl rfl rfl rfl rfl rfl rfl
              · dsimp only [EncVarintStackFrame]; sep_perm

/-- Pre-reserved `prost::encoding::varint::encode_varint` (`ratchetEncodeVarintAtom`, `247i`)
over `CliSpqrSendLoadedCtx`. -/
theorem ratchet_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  ratchet_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
    (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))

end LibsignalBinary.Proofs.Cli.SpqrSendVarint
