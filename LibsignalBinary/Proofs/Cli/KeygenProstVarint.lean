/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# `prost::encoding::varint::encode_varint::<Vec<u8>>` (`C002`) Pre-Reserved Proof (`Cli.KeygenProstVarint`)

Proves `cli_encode_varint_cap_atom_ok` and `cli_encode_varint_cap_sym_ok` (`C07`, `244` insns,
zero heap allocations) for `cliEncodeVarintAtom` against `prostEncodeVarintCapSpec` for all
`val.toNat < 2 ^ 63`.

Strategy: direct port of `Cli.SpqrSendVarint` (9-byte unrolled LEB128 fast path via `cap_at_200`
and `cap_at_1dc`). LLVM IPSCCP dead-code-eliminated the 10th-byte `tbz x0, #0x3f` branch in the
crate-local `libsignal_cli` monomorphization (`244` insns vs `247` in `ratchetEncodeVarintAtom`)
because all 4 call sites in `C001` (`SignedPreKeyRecordStructure::encode_to_vec`) pass `u32` IDs
or `Vec::len() < 2 ^ 63`.

Note: `val.toNat < 2 ^ 63` rules out the 9-byte `0x8000000000000000#64` edge case
(where `encodeVarint` produces 10 bytes).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenProstVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  reaches_pull_pure_4 reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at
  encodeVarint_len_pos bv64_cap_ne_len bv64_ofNat_add_one
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv_shr_shr shr7_lt_80_iff shr14_lt_80_iff shr_lt_80_iff_next_zero
  cont_w0_eq cont_w32_shr_eq lsr64_ubfm_eq cont_x64_shr_eq
  encodeVarint_1 encodeVarint_step encodeVarint_term
  hs_4000_iff hs_200000_iff rem_pos
  store_byte_merge swap_past_ctx_regs
  EncVarintSavedRegs encVarintSavedRegs_step EncVarintStackFrame
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx cliEncodeVarintAtom cliEncodeVarintSym
)

private abbrev CapPost (vecPtr bufPtr : BitVec 64) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap outFull

private theorem regs_norm_200 {rb rCur : MachineRegs} {bVal vecPtr : BitVec 64} {used cap : Nat}
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = bVal) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap) :
    rCur = { rCur with
      x0 := bVal, x1 := vecPtr, x8 := BitVec.ofNat 64 used,
      x9 := BitVec.ofNat 64 cap, sp := rb.sp - 48#64 } := by
  have hsp := hs.1
  cases rCur; dsimp at hx0 hx1 hx8 hx9 hsp; subst hx0 hx1 hx8 hx9 hsp; rfl

private theorem cap_at_200 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (bVal vecPtr bufPtr : BitVec 64) (cap used : Nat)
    (bs pref out : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hlen : used + 1 ≤ cap)
    (hp_len : (bs ++ pref).length = used) (henc : out = pref ++ [bVal.truncate 8])
    (hctx : ctx ⊢ CodeAtomLoaded cliEncodeVarintAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = bVal) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap) :
    Reaches onExit (pl.atomAddr cliEncodeVarintAtom.id + 0x200#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 used) ∗
        ptsTo bufPtr .full (bs ++ pref) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used))
      (CapPost vecPtr bufPtr cap (bs ++ out) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  conv => arg 3; arg 2; arg 1; rw [regs_norm_200 hs hx0 hx1 hx8 hx9]
  have hc0 : cap ≠ 0 := by omega
  have hout_len : (bs ++ out).length = used + 1 := by
    rw [henc, ← List.append_assoc, List.length_append, hp_len]; rfl
  have hcs_cur := hs.2
  sym_steps; sym_branch hcap
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap
  · rw [uninit_split_at bufPtr used 1 cap hlen hbufBd]
    sym_steps
    rw [bv64_ofNat_add_one (by omega : used + 1 < 2 ^ 64)]
    sym_stack_free
    sym_ret
    unfold SpqrByteVecCapOwn
    simp only [hc0, ↓reduceIte, List.length_append]
    have hout_sum : bs.length + out.length = used + 1 := by
      rw [← List.length_append, hout_len]
    rw [hout_sum, henc, ← List.append_assoc, ← hp_len]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ pref) (bVal.truncate 8) (by rw [hp_len]; omega))]
    rw [hp_len]
    sep_frame

private theorem regs_norm_1dc {rb rCur : MachineRegs} {val vecPtr bufPtr : BitVec 64} {used cap : Nat}
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = val) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap)
    (hx10 : rCur.x10 = bufPtr) (hx11 : rCur.x11 = val >>> 35) (hx12 : rCur.x12 = val >>> 28) :
    rCur = { rCur with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 used, x9 := BitVec.ofNat 64 cap,
      x10 := bufPtr, x11 := val >>> 35, x12 := val >>> 28, sp := rb.sp - 48#64 } := by
  have hsp := hs.1
  cases rCur; dsimp at hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp
  subst hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp; rfl

private theorem shr56_lt_80_of_lt_pow63 {v : BitVec 64} (hv : v.toNat < 2 ^ 63) :
    (v >>> 56) < 0x80#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 2 ^ 56 < 128; omega

private theorem cap_at_1dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs p4 : List (BitVec 8)) (rb : MachineRegs)
    (hval63 : val.toNat < 2 ^ 63)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hp4_only : p4.length = 4) (hp4_len : (bs ++ p4).length = bs.length + 4)
    (henc5 : encodeVarint val =
      p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35))
    (hctx : ctx ⊢ CodeAtomLoaded cliEncodeVarintAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = val) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 (bs.length + 4)) (hx9 : rCur.x9 = BitVec.ofNat 64 cap)
    (hx10 : rCur.x10 = bufPtr) (hx11 : rCur.x11 = val >>> 35) (hx12 : rCur.x12 = val >>> 28) :
    Reaches onExit (pl.atomAddr cliEncodeVarintAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 4)) ∗
        ptsTo bufPtr .full (bs ++ p4) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 4)) (cap - (bs.length + 4)))
      (CapPost vecPtr bufPtr cap (bs ++ encodeVarint val) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  conv => arg 3; arg 2; arg 1; rw [regs_norm_1dc hs hx0 hx1 hx8 hx9 hx10 hx11 hx12]
  have hlen5 : bs.length + 6 ≤ cap := by
    have := rem_pos 5 (val >>> 35)
    rw [henc5, List.length_append, List.length_cons, hp4_only] at hfit; omega
  sym_steps; sym_branch hcap5
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap5
  · rw [uninit_split_at bufPtr (bs.length + 4) 1 cap (by omega) hbufBd]; sym_steps
    try rw [lsr64_ubfm_eq]
    rw [cont_x64_shr_eq val 28, bv64_ofNat_add_one (by omega : (bs.length + 4) + 1 < 2 ^ 64), ← hp4_len]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p4)
      ((val >>> 28).truncate 8 ||| 0x80#8) (by rw [hp4_len]; omega))]
    rw [hp4_len, List.append_assoc]
    let p5 := p4 ++ [(val >>> 28).truncate 8 ||| 0x80#8]
    have hp5_only : p5.length = 5 := by simp [p5, hp4_only]
    have hp5_len : (bs ++ p5).length = bs.length + 5 := by rw [List.length_append, hp5_only]
    sym_branch hbr6; swap
    · have hv5_lt : (val >>> 35) < 0x80#64 :=
        (shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr6)
      have henc : encodeVarint val = p5 ++ [(val >>> 35).truncate 8] := by
        rw [henc5, encodeVarint_term hv5_lt]; simp [p5]
      sym_steps to 0x200
      apply reaches_perm_from_2nd
      · refine cap_at_200 (val >>> 35) vecPtr bufPtr cap (bs.length + 5) bs p5 (encodeVarint val) rb
          hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen5 hp5_len henc hctx ?_ ?_ ?_ ?_ ?_
        · exact encVarintSavedRegs_step hs
        all_goals rfl
      · dsimp only [EncVarintStackFrame]; sep_perm
    · have hv5_nlt : ¬ (val >>> 35) < 0x80#64 :=
        mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr6)
      have henc6 : encodeVarint val =
          p5 ++ ((val >>> 35).truncate 8 ||| 0x80#8) :: encodeVarintAux 4 (val >>> 42) := by
        rw [henc5, encodeVarint_step hv5_nlt, bv_shr_shr val 35 7]; simp [p5]
      have hlen6 : bs.length + 7 ≤ cap := by
        have := rem_pos 4 (val >>> 42)
        rw [henc6, List.length_append, List.length_cons, hp5_only] at hfit; omega
      sym_steps; sym_branch hcap6
      · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap6
      · rw [uninit_split_at bufPtr (bs.length + 5) 1 cap (by omega) hbufBd]; sym_steps
        try rw [lsr64_ubfm_eq]
        rw [cont_x64_shr_eq val 35, bv64_ofNat_add_one (by omega : (bs.length + 5) + 1 < 2 ^ 64), ← hp5_len]
        sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p5)
          ((val >>> 35).truncate 8 ||| 0x80#8) (by rw [hp5_len]; omega))]
        rw [hp5_len, List.append_assoc]
        let p6 := p5 ++ [(val >>> 35).truncate 8 ||| 0x80#8]
        have hp6_only : p6.length = 6 := by simp [p6, hp5_only]
        have hp6_len : (bs ++ p6).length = bs.length + 6 := by rw [List.length_append, hp6_only]
        sym_branch hbr7
        · have hv6_lt : (val >>> 42) < 0x80#64 :=
            (shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr7)
          have henc : encodeVarint val = p6 ++ [(val >>> 42).truncate 8] := by
            rw [henc6, encodeVarint_term hv6_lt]; simp [p6]
          sym_steps to 0x200
          apply reaches_perm_from_2nd
          · refine cap_at_200 (val >>> 42) vecPtr bufPtr cap (bs.length + 6) bs p6 (encodeVarint val) rb
              hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen6 hp6_len henc hctx ?_ ?_ ?_ ?_ ?_
            · exact encVarintSavedRegs_step hs
            all_goals rfl
          · dsimp only [EncVarintStackFrame]; sep_perm
        · have hv6_nlt : ¬ (val >>> 42) < 0x80#64 :=
            mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr7)
          have henc7 : encodeVarint val =
              p6 ++ ((val >>> 42).truncate 8 ||| 0x80#8) :: encodeVarintAux 3 (val >>> 49) := by
            rw [henc6, encodeVarint_step hv6_nlt, bv_shr_shr val 42 7]; simp [p6]
          have hlen7 : bs.length + 8 ≤ cap := by
            have := rem_pos 3 (val >>> 49)
            rw [henc7, List.length_append, List.length_cons, hp6_only] at hfit; omega
          sym_steps; sym_branch hcap7
          · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap7
          · rw [uninit_split_at bufPtr (bs.length + 6) 1 cap (by omega) hbufBd]; sym_steps
            try rw [lsr64_ubfm_eq]
            rw [cont_x64_shr_eq val 42, bv64_ofNat_add_one (by omega : (bs.length + 6) + 1 < 2 ^ 64), ← hp6_len]
            sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p6)
              ((val >>> 42).truncate 8 ||| 0x80#8) (by rw [hp6_len]; omega))]
            rw [hp6_len, List.append_assoc]
            let p7 := p6 ++ [(val >>> 42).truncate 8 ||| 0x80#8]
            have hp7_only : p7.length = 7 := by simp [p7, hp6_only]
            have hp7_len : (bs ++ p7).length = bs.length + 7 := by rw [List.length_append, hp7_only]
            sym_branch hbr8; swap
            · have hv7_lt : (val >>> 49) < 0x80#64 :=
                (shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr8)
              have henc : encodeVarint val = p7 ++ [(val >>> 49).truncate 8] := by
                rw [henc7, encodeVarint_term hv7_lt]; simp [p7]
              sym_steps to 0x200
              apply reaches_perm_from_2nd
              · refine cap_at_200 (val >>> 49) vecPtr bufPtr cap (bs.length + 7) bs p7 (encodeVarint val) rb
                  hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen7 hp7_len henc hctx ?_ ?_ ?_ ?_ ?_
                · exact encVarintSavedRegs_step hs
                all_goals rfl
              · dsimp only [EncVarintStackFrame]; sep_perm
            · have hv7_nlt : ¬ (val >>> 49) < 0x80#64 :=
                mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr8)
              have hv8_lt : (val >>> 56) < 0x80#64 := shr56_lt_80_of_lt_pow63 hval63
              have henc8 : encodeVarint val =
                  p7 ++ ((val >>> 49).truncate 8 ||| 0x80#8) :: [(val >>> 56).truncate 8] := by
                rw [henc7, encodeVarint_step hv7_nlt, bv_shr_shr val 49 7, encodeVarint_term hv8_lt]
                simp [p7]
              have hlen8 : bs.length + 9 ≤ cap := by
                rw [henc8, List.length_append, List.length_cons, List.length_singleton, hp7_only] at hfit
                omega
              sym_steps; sym_branch hcap8
              · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap8
              · rw [uninit_split_at bufPtr (bs.length + 7) 1 cap (by omega) hbufBd]
                sym_steps to 0x200
                rw [cont_x64_shr_eq val 49, bv64_ofNat_add_one (by omega : (bs.length + 7) + 1 < 2 ^ 64), ← hp7_len]
                sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p7)
                  ((val >>> 49).truncate 8 ||| 0x80#8) (by rw [hp7_len]; omega))]
                rw [hp7_len, List.append_assoc, swap_past_ctx_regs]
                let p8 := p7 ++ [(val >>> 49).truncate 8 ||| 0x80#8]
                have hp8_len : (bs ++ p8).length = bs.length + 8 := by simp [p8, hp7_only]
                have henc : encodeVarint val = p8 ++ [(val >>> 56).truncate 8] := by
                  rw [henc8]; simp [p8]
                apply reaches_perm_from_2nd
                · refine cap_at_200 (val >>> 56) vecPtr bufPtr cap (bs.length + 8) bs p8 (encodeVarint val) rb
                    hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen8 hp8_len henc hctx ?_ ?_ ?_ ?_ ?_
                  · exact encVarintSavedRegs_step hs
                  all_goals rfl
                · dsimp only [EncVarintStackFrame]; sep_perm

private theorem regs_set_x0_x1 {rb : MachineRegs} {v p : BitVec 64}
    (hx0 : rb.x0 = v) (hx1 : rb.x1 = p) :
    rb = { rb with x0 := v, x1 := p } := by
  cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl

/-- Pre-reserved `prost::encoding::varint::encode_varint::<Vec<u8>>` (`C002`) atom contract
for `val < 2^63` (`C07`). -/
theorem cli_encode_varint_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplK : CliKeygenPlacement pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hval63 : val.toNat < 2 ^ 63) :
    AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  let _ := hplK
  have hctx : ctx ⊢ CodeAtomLoaded cliEncodeVarintAtom pl :=
    hctxK.trans (by unfold CliKeygenLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostEncodeVarintCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfit⟩ => ?_
  conv => arg 3; unfold SpqrByteVecCapOwn
  refine reaches_pull_pure_4 fun ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩ => ?_
  have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
  have hcap_ne0 : cap ≠ 0 := by omega
  conv => arg 3; simp only [hcap_ne0, ↓reduceIte]
  conv => arg 3; arg 2; arg 1; rw [regs_set_x0_x1 hx0 hx1]
  sym_stack_alloc 48
  sym_steps
  have hs0 : EncVarintSavedRegs rb { rb with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 bs.length, x9 := BitVec.ofNat 64 cap,
      x29 := rb.sp - 48#64 + 16#64, sp := rb.sp - 48#64,
      pstate := Carbon.subPState val 128#64 } := ⟨rfl, {}⟩
  sym_branch hbr1
  · have hlt0 : val < 0x80#64 := by simpa using hbr1
    have henc : encodeVarint val = [] ++ [val.truncate 8] := encodeVarint_1 hlt0
    have hlen1 : bs.length + 1 ≤ cap := by rw [henc] at hfit; simpa using hfit
    have hnil : ptsTo bufPtr .full bs = ptsTo bufPtr .full (bs ++ []) := by rw [List.append_nil]
    rw [hnil]
    apply reaches_perm_from_2nd
    · refine cap_at_200 val vecPtr bufPtr cap bs.length bs [] (encodeVarint val) rb
        hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen1 (by simp) henc hctx ?_ ?_ ?_ ?_ ?_
      · exact hs0
      all_goals rfl
    · dsimp only [EncVarintStackFrame]; sep_perm
  · have hnlt0 : ¬ val < 0x80#64 := by simpa using hbr1
    have henc1 : encodeVarint val = (val.truncate 8 ||| 0x80#8) :: encodeVarintAux 9 (val >>> 7) := by
      unfold encodeVarint; exact encodeVarint_step hnlt0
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
      · have hv1_lt : (val >>> 7) < 0x80#64 := (shr7_lt_80_iff val).mpr (by simpa using hbr2)
        have henc : encodeVarint val = p1 ++ [(val >>> 7).truncate 8] := by
          rw [henc1, encodeVarint_term hv1_lt]; rfl
        sym_steps to 0x200
        apply reaches_perm_from_2nd
        · refine cap_at_200 (val >>> 7) vecPtr bufPtr cap (bs.length + 1) bs p1 (encodeVarint val) rb
            hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen1 hp1_len henc hctx ?_ ?_ ?_ ?_ ?_
          · exact encVarintSavedRegs_step hs0
          all_goals rfl
        · dsimp only [EncVarintStackFrame]; sep_perm
      · have hv1_nlt : ¬ (val >>> 7) < 0x80#64 := (hs_4000_iff val).mp (by simpa using hbr2)
        have henc2 : encodeVarint val =
            p1 ++ ((val >>> 7).truncate 8 ||| 0x80#8) :: encodeVarintAux 8 (val >>> 14) := by
          rw [henc1, encodeVarint_step hv1_nlt, bv_shr_shr val 7 7]; rfl
        have hlen2 : bs.length + 3 ≤ cap := by
          have := rem_pos 8 (val >>> 14)
          simp only [henc2, p1, List.length_append, List.length_cons, List.length_nil] at hfit; omega
        sym_steps; sym_branch hcap2
        · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap2
        · rw [uninit_split_at bufPtr (bs.length + 1) 1 cap (by omega) hbufBd]; sym_steps
          rw [cont_w32_shr_eq val 7 (by decide),
              bv64_ofNat_add_one (by omega : (bs.length + 1) + 1 < 2 ^ 64), ← hp1_len]
          sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p1)
            ((val >>> 7).truncate 8 ||| 0x80#8) (by rw [hp1_len]; omega))]
          rw [hp1_len, List.append_assoc]
          let p2 := p1 ++ [(val >>> 7).truncate 8 ||| 0x80#8]
          have hp2_len : (bs ++ p2).length = bs.length + 2 := by simp [p2, p1]
          sym_branch hbr3; swap
          · have hv2_lt : (val >>> 14) < 0x80#64 := (shr14_lt_80_iff val).mpr (by simpa using hbr3)
            have henc : encodeVarint val = p2 ++ [(val >>> 14).truncate 8] := by
              rw [henc2, encodeVarint_term hv2_lt]; rfl
            sym_steps to 0x200
            apply reaches_perm_from_2nd
            · refine cap_at_200 (val >>> 14) vecPtr bufPtr cap (bs.length + 2) bs p2 (encodeVarint val) rb
                hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen2 hp2_len henc hctx ?_ ?_ ?_ ?_ ?_
              · exact encVarintSavedRegs_step hs0
              all_goals rfl
            · dsimp only [EncVarintStackFrame]; sep_perm
          · have hv2_nlt : ¬ (val >>> 14) < 0x80#64 := (hs_200000_iff val).mp (by simpa using hbr3)
            have henc3 : encodeVarint val =
                p2 ++ ((val >>> 14).truncate 8 ||| 0x80#8) :: encodeVarintAux 7 (val >>> 21) := by
              rw [henc2, encodeVarint_step hv2_nlt, bv_shr_shr val 14 7]; simp [p2, p1]
            have hlen3 : bs.length + 4 ≤ cap := by
              have := rem_pos 7 (val >>> 21)
              simp only [henc3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit
              omega
            sym_steps; sym_branch hcap3
            · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap3
            · rw [uninit_split_at bufPtr (bs.length + 2) 1 cap (by omega) hbufBd]; sym_steps
              try rw [lsr64_ubfm_eq]
              rw [cont_w32_shr_eq val 14 (by decide),
                  bv64_ofNat_add_one (by omega : (bs.length + 2) + 1 < 2 ^ 64), ← hp2_len]
              sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p2)
                ((val >>> 14).truncate 8 ||| 0x80#8) (by rw [hp2_len]; omega))]
              rw [hp2_len, List.append_assoc]
              let p3 := p2 ++ [(val >>> 14).truncate 8 ||| 0x80#8]
              have hp3_len : (bs ++ p3).length = bs.length + 3 := by simp [p3, p2, p1]
              sym_branch hbr4; swap
              · have hv3_lt : (val >>> 21) < 0x80#64 :=
                  (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr4)
                have henc : encodeVarint val = p3 ++ [(val >>> 21).truncate 8] := by
                  rw [henc3, encodeVarint_term hv3_lt]; simp [p3]
                sym_steps to 0x200
                apply reaches_perm_from_2nd
                · refine cap_at_200 (val >>> 21) vecPtr bufPtr cap (bs.length + 3) bs p3 (encodeVarint val) rb
                    hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen3 hp3_len henc hctx ?_ ?_ ?_ ?_ ?_
                  · exact encVarintSavedRegs_step hs0
                  all_goals rfl
                · dsimp only [EncVarintStackFrame]; sep_perm
              · have hv3_nlt : ¬ (val >>> 21) < 0x80#64 :=
                  mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr4)
                have henc4 : encodeVarint val =
                    p3 ++ ((val >>> 21).truncate 8 ||| 0x80#8) :: encodeVarintAux 6 (val >>> 28) := by
                  rw [henc3, encodeVarint_step hv3_nlt, bv_shr_shr val 21 7]; simp [p3]
                have hlen4 : bs.length + 5 ≤ cap := by
                  have := rem_pos 6 (val >>> 28)
                  simp only [henc4, p3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit
                  omega
                sym_steps; sym_branch hcap4
                · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap4
                · rw [uninit_split_at bufPtr (bs.length + 3) 1 cap (by omega) hbufBd]; sym_steps
                  try rw [lsr64_ubfm_eq]
                  rw [cont_w32_shr_eq val 21 (by decide),
                      bv64_ofNat_add_one (by omega : (bs.length + 3) + 1 < 2 ^ 64), ← hp3_len]
                  sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p3)
                    ((val >>> 21).truncate 8 ||| 0x80#8) (by rw [hp3_len]; omega))]
                  rw [hp3_len, List.append_assoc]
                  let p4 := p3 ++ [(val >>> 21).truncate 8 ||| 0x80#8]
                  have hp4_only : p4.length = 4 := rfl
                  have hp4_len : (bs ++ p4).length = bs.length + 4 := by rw [List.length_append, hp4_only]
                  sym_branch hbr5; swap
                  · have hv4_lt : (val >>> 28) < 0x80#64 :=
                      (shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr5)
                    have henc : encodeVarint val = p4 ++ [(val >>> 28).truncate 8] := by
                      rw [henc4, encodeVarint_term hv4_lt]; simp [p4]
                    sym_steps to 0x200
                    apply reaches_perm_from_2nd
                    · refine cap_at_200 (val >>> 28) vecPtr bufPtr cap (bs.length + 4) bs p4 (encodeVarint val) rb
                        hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hlen4 hp4_len henc hctx ?_ ?_ ?_ ?_ ?_
                      · exact encVarintSavedRegs_step hs0
                      all_goals rfl
                    · dsimp only [EncVarintStackFrame]; sep_perm
                  · have hv4_nlt : ¬ (val >>> 28) < 0x80#64 :=
                      mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr5)
                    have henc5 : encodeVarint val =
                        p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35) := by
                      rw [henc4, encodeVarint_step hv4_nlt, bv_shr_shr val 28 7]; simp [p4]
                    apply reaches_perm_from_2nd
                    · refine cap_at_1dc val vecPtr bufPtr cap bs p4 rb hval63
                        hsp hsp_bound hvec24 hcap63 hbufNe hbufBd hfit hp4_only hp4_len henc5 hctx
                        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · exact encVarintSavedRegs_step hs0
                      all_goals rfl
                    · dsimp only [EncVarintStackFrame]; sep_perm

/-- Symbol-addressed `cliEncodeVarintSym` contract for `val < 2^63` (`0-sorry` wrapper). -/
theorem cli_encode_varint_cap_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplK : CliKeygenPlacement pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hval63 : val.toNat < 2 ^ 63) :
    AbiCallOk onExit (pl.symAddr cliEncodeVarintSym) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  rw [hplK.sym_encode_varint]
  exact cli_encode_varint_cap_atom_ok hplK hctxK val vecPtr bufPtr cap bs hval63

end LibsignalBinary.Proofs.Cli.KeygenProstVarint
