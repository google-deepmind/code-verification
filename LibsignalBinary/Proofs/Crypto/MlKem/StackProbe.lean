/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import

/-!
# AArch64 Stack-Clash Page-Probe Prologue Verification (`LibsignalBinary.Proofs.Crypto.MlKem.StackProbe`)

In `aarch64-unknown-linux-musl` builds with `rustc` 1.98.1, LLVM lowers multi-kilobyte stack
allocations to inline `-fstack-clash-protection` 4 KiB page-probe sequences rather than an external
`__rust_probestack` symbol:
1. **Unrolled 4 KiB page probes** (`sub sp, sp, #0x1, lsl #12; str xzr, [sp]`, preserving all
   `x0..x30`, `v0..v31`, and `pstate` — used in `validate_pk_bytes`, `encapsulate2`, and 4x unrolled
   in `encapsulate1_serialized`),
2. **Sub-page remainder probes** (`sub sp, sp, #imm12; str xzr, [sp]`, preserving all `x0..x30`,
   `v0..v31`, and `pstate` — used in `encapsulate2`, `decapsulate_compressed_key`,
   `generate_keypair_compressed`, and `kyber_decapsulate`),
3. **Custom-register multi-page `x9` probe loop** (`sub x9, sp, #nPages, lsl #12` followed by
   `loop: sub sp, sp, #0x1, lsl #12; cmp sp, x9; str xzr, [sp]; b.ne loop` — clobbering ONLY `x9`
   and `pstate` while preserving all argument/sret/callee-saved GPRs `x0..x8`, `x10..x30` and all
   SIMD registers `v0..v31`, used for `6..8`-page frames in `decapsulate_compressed_key`,
   `generate_keypair_compressed`, `kyber_encapsulate`, and `kyber_decapsulate`).

All `str xzr, [sp]` page touches are absorbed cleanly back into `ptsToUninit` via `bupd`
(`stackFrame_ptsTo_to_uninit_len`), yielding uniform `StackBelow` + `ptsToUninit` postconditions
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.StackProbe

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Entails Reaches regsOwn ptsTo ptsToUninit ptsToUninit_add
  StackBelow stackBelow_alloc stackFrame_ptsTo_to_uninit_len spAligned_of_mod16
  mod16_sub_aligned subPState evalPureInstr? evalMemWrite? checkMemSPAligned
  step_atom_memWrite_uninit_prefix_noReloc sepConj_mono_left bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded relocSiteAt step_atom_pure_noReloc)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
)

/-! ## 1. Arithmetic & `ptsToUninit` Page-Touch Absorption Helpers -/

private theorem pc_add_4 {base : BitVec 64} {off : Nat} (hu64 : off + 4 < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  have _ := hu64
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bne_back12_offset (base : BitVec 64) (loopOff : Nat)
    (hu64 : loopOff + 12 < 2 ^ 64) :
    (base + BitVec.ofNat 64 loopOff) - (base + BitVec.ofNat 64 (loopOff + 12)) =
      0xfffffffffffffff4#64 := by
  have _ := hu64
  have h12 : base + BitVec.ofNat 64 (loopOff + 12) = (base + BitVec.ofNat 64 loopOff) + 12#64 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h12]
  generalize base + BitVec.ofNat 64 loopOff = p
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hp : p.toNat < 2 ^ 64 := p.isLt
  omega

/-- Absorb an 8-byte `str xzr, [sp]` zero-probe write back into `ptsToUninit addr totalLen`. -/
theorem absorb_probe_touch (addr : BitVec 64) {totalLen : Nat}
    (hbnd : 8 ≤ totalLen) (hu64 : totalLen ≤ 2 ^ 64) :
    (ptsTo addr .full (leBytes64 0#64) ∗ ptsToUninit (addr + 8#64) (totalLen - 8)) ⊢
      |==> ptsToUninit addr totalLen := by
  have h0 : ptsTo addr .full (leBytes64 0#64) ⊢ |==> ptsToUninit addr 8 :=
    stackFrame_ptsTo_to_uninit_len rfl
  refine Entails.trans (sepConj_mono_left _ h0)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hadd : 8 + (totalLen - 8) ≤ 2 ^ 64 := by omega
  have heq : ptsToUninit addr totalLen =
      (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) (totalLen - 8)) := by
    conv => lhs; rw [show totalLen = 8 + (totalLen - 8) by omega]
    exact ptsToUninit_add hadd
  rw [← heq]
  exact Entails.rfl

private theorem decode_sub_sp_page :
    Arm64.decode 0xd14007ff#32 = some (.addSubImm .W64 .SUB .sp .sp 1#12 true) := by decide

private theorem decode_str_xzr_sp :
    Arm64.decode 0xf90003ff#32 = some (.str .X64 .xzr (.Offset .sp 0#64)) := by decide

private theorem decode_cmp_sp_x9 :
    Arm64.decode 0xeb2963ff#32 = some (.addSubExt .W64 .SUBS .xzr .sp .x9 .UXTX 0) := by decide

private theorem decode_bne_back12 :
    Arm64.decode 0x54ffffa1#32 = some (.bCond .NE 0xfffffffffffffff4#64) := by decide

/-! ## 2. Single-Page (`4096` B) & Sub-Page Remainder Inline Stack Probes -/

/-- Step a 2-instruction 4 KiB page probe (`sub sp, sp, #0x1, lsl #12; str xzr, [sp]`),
    preserving all GPRs `x0..x30`, all SIMD registers `v0..v31`, and `pstate`. -/
theorem step_probe_page {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off cap : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 4096 ≤ cap)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 8 ≤ atom.bytes.length := by atom_decide)
    (hoff_u64 : off + 8 < 2 ^ 64 := by atom_decide)
    (hnone0 : relocSiteAt atom.relocs off = none := by atom_decide)
    (hnone1 : relocSiteAt atom.relocs (off + 4) = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hw0 : word32OfBytesLE atom.bytes off = 0xd14007ff#32 := by atom_decide)
    (hw1 : word32OfBytesLE atom.bytes (off + 4) = 0xf90003ff#32 := by atom_decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8))
      (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
        StackBelow (rb.sp - 4096#64) (cap - 4096) ∗
        ptsToUninit (rb.sp - 4096#64) 4096 ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have halloc :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) ⊢
      (⌜4096 ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - 4096#64) 4096 ∗
          (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R))) := by
    have hs := stackBelow_alloc (sp := rb.sp) hcap
    have hrw : BitVec.ofNat 64 4096 = 4096#64 := rfl
    rw [hrw] at hs
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono_left _ hs))) ?_
    sep_cancel
  refine AtomSep.Reaches.mono_pre halloc (Reaches.pure_left fun _hsp_le => ?_)
  have hdec0 : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.addSubImm .W64 .SUB .sp .sp 1#12 true) := hw0 ▸ decode_sub_sp_page
  refine step_atom_pure_noReloc hctx hoff_align (by omega) hnone0 halign_atom hdec0 rfl ?_
  rw [pc_add_4 (by omega)]
  have hsp1 : ({ rb with sp := rb.sp - 4096#64 } : MachineRegs).spAligned = true :=
    spAligned_of_mod16 (mod16_sub_aligned hsp rfl)
  have hdec1 : Arm64.decode (word32OfBytesLE atom.bytes (off + 4)) =
      some (.str .X64 .xzr (.Offset .sp 0#64)) := hw1 ▸ decode_str_xzr_sp
  have hchk1 : checkMemSPAligned (.str .X64 .xzr (.Offset .sp 0#64))
      { rb with sp := rb.sp - 4096#64 } = true := hsp1
  refine step_atom_memWrite_uninit_prefix_noReloc hctx (by omega) hoff_bound hnone1 halign_atom
    hdec1 hchk1 rfl (BitVec.add_zero _) (show 8 ≤ 4096 by decide) ?_
  rw [pc_add_4 hoff_u64]
  have habs :
      (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
        ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
        ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
        (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) ⊢
      |==> (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
        StackBelow (rb.sp - 4096#64) (cap - 4096) ∗
        ptsToUninit (rb.sp - 4096#64) 4096 ∗ R) := by
    have ht := absorb_probe_touch (rb.sp - 4096#64) (totalLen := 4096) (by decide) (by decide)
    have hperm1 :
        (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
          ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
          (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) =
        ((ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - 4096#64) + 8#64) (4096 - 8)) ∗
          (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
            StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) := by
      change _ = ((ptsTo _ .full _ ∗ ptsToUninit _ 4088) ∗ _); sep_perm
    rw [hperm1]
    refine Entails.trans (sepConj_mono_left _ ht)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    sep_cancel
  exact AtomSep.Reaches.bupd_left habs hcont

/-- Step a 2-instruction sub-page remainder probe (`sub sp, sp, #imm12; str xzr, [sp]`),
    preserving all GPRs `x0..x30`, all SIMD registers `v0..v31`, and `pstate`. -/
theorem step_probe_rem {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off cap : Nat} {imm12 : BitVec 12}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : imm12.toNat ≤ cap)
    (himm_ge8 : 8 ≤ imm12.toNat := by decide)
    (himm_align : ((imm12.zeroExtend 64 &&& 0b1111#64) == 0#64) = true := by decide)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 8 ≤ atom.bytes.length := by atom_decide)
    (hoff_u64 : off + 8 < 2 ^ 64 := by atom_decide)
    (hnone0 : relocSiteAt atom.relocs off = none := by atom_decide)
    (hnone1 : relocSiteAt atom.relocs (off + 4) = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec0 : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.addSubImm .W64 .SUB .sp .sp imm12 false) := by atom_decide)
    (hw1 : word32OfBytesLE atom.bytes (off + 4) = 0xf90003ff#32 := by atom_decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8))
      (ctx ∗ regsOwn { rb with sp := rb.sp - imm12.zeroExtend 64 } ∗
        StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗
        ptsToUninit (rb.sp - imm12.zeroExtend 64) imm12.toNat ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have himm_eq : BitVec.ofNat 64 imm12.toNat = imm12.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have halloc :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) ⊢
      (⌜imm12.toNat ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - imm12.zeroExtend 64) imm12.toNat ∗
          (StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗ R))) := by
    have hs := stackBelow_alloc (sp := rb.sp) hcap
    rw [himm_eq] at hs
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono_left _ hs))) ?_
    sep_cancel
  refine AtomSep.Reaches.mono_pre halloc (Reaches.pure_left fun _hsp_le => ?_)
  refine step_atom_pure_noReloc hctx hoff_align (by omega) hnone0 halign_atom hdec0 rfl ?_
  rw [pc_add_4 (by omega)]
  have hsp1 : ({ rb with sp := rb.sp - imm12.zeroExtend 64 } : MachineRegs).spAligned = true :=
    spAligned_of_mod16 (mod16_sub_aligned hsp himm_align)
  have hdec1 : Arm64.decode (word32OfBytesLE atom.bytes (off + 4)) =
      some (.str .X64 .xzr (.Offset .sp 0#64)) := hw1 ▸ decode_str_xzr_sp
  refine step_atom_memWrite_uninit_prefix_noReloc hctx (by omega) hoff_bound hnone1 halign_atom
    hdec1 hsp1 rfl (BitVec.add_zero _) himm_ge8 ?_
  rw [pc_add_4 hoff_u64]
  have hu64 : imm12.toNat ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans imm12.isLt (by decide))
  have habs :
      (ctx ∗ regsOwn { rb with sp := rb.sp - imm12.zeroExtend 64 } ∗
        ptsTo (rb.sp - imm12.zeroExtend 64) .full (leBytes64 0#64) ∗
        ptsToUninit ((rb.sp - imm12.zeroExtend 64) + 8#64) (imm12.toNat - 8) ∗
        (StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗ R)) ⊢
      |==> (ctx ∗ regsOwn { rb with sp := rb.sp - imm12.zeroExtend 64 } ∗
        StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗
        ptsToUninit (rb.sp - imm12.zeroExtend 64) imm12.toNat ∗ R) := by
    have ht := absorb_probe_touch (rb.sp - imm12.zeroExtend 64) himm_ge8 hu64
    have hperm1 :
        (ctx ∗ regsOwn { rb with sp := rb.sp - imm12.zeroExtend 64 } ∗
          ptsTo (rb.sp - imm12.zeroExtend 64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - imm12.zeroExtend 64) + 8#64) (imm12.toNat - 8) ∗
          (StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗ R)) =
        ((ptsTo (rb.sp - imm12.zeroExtend 64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - imm12.zeroExtend 64) + 8#64) (imm12.toNat - 8)) ∗
          (ctx ∗ regsOwn { rb with sp := rb.sp - imm12.zeroExtend 64 } ∗
            StackBelow (rb.sp - imm12.zeroExtend 64) (cap - imm12.toNat) ∗ R)) := by sep_perm
    rw [hperm1]
    refine Entails.trans (sepConj_mono_left _ ht)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    sep_cancel
  exact AtomSep.Reaches.bupd_left habs hcont

/-! ## 3. Multi-Page `x9` Stack-Probe Loop (`sub x9, sp, #nPages, lsl #12` + 4-Insn Loop) -/

private theorem bv_sub_page_step (sp : BitVec 64) (k : Nat)
    (hle : 4096 * (k + 2) ≤ sp.toNat) :
    (sp - 4096#64) - BitVec.ofNat 64 (4096 * (k + 1)) =
      sp - BitVec.ofNat 64 (4096 * (k + 2)) := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have hk1 : (BitVec.ofNat 64 (4096 * (k + 1))).toNat = 4096 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (BitVec.ofNat 64 (4096 * (k + 2))).toNat = 4096 * (k + 2) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : (sp - 4096#64).toNat = sp.toNat - 4096 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h4096]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hk1, hk2]
  omega

private theorem sp1_bne_target (sp : BitVec 64) (k : Nat)
    (hle : 4096 * (k + 2) ≤ sp.toNat) :
    ((sp - 4096#64) != (sp - BitVec.ofNat 64 (4096 * (k + 2)))) = true := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have hk2 : (BitVec.ofNat 64 (4096 * (k + 2))).toNat = 4096 * (k + 2) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [bne_iff_ne]
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h4096, hk2] at ht
  omega

private theorem spFinal_add_pages (sp : BitVec 64) (k : Nat)
    (hle : 4096 * (k + 2) ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 (4096 * (k + 2))) + BitVec.ofNat 64 (4096 * (k + 1)) =
      sp - 4096#64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  have hk1 : (BitVec.ofNat 64 (4096 * (k + 1))).toNat = 4096 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (BitVec.ofNat 64 (4096 * (k + 2))).toNat = 4096 * (k + 2) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h4096, hk1, hk2,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine AtomSep.pure_sepConj_elim_left fun hcap => ?_
  exact AtomSep.pure_sepConj_intro_left hcap (AtomSep.pure_sepConj_intro_left hcap Entails.rfl)

private theorem eval_sub_sp_page (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc (.addSubImm .W64 .SUB .sp .sp 1#12 true) rb =
      some (pc + 4#64, { rb with sp := rb.sp - 4096#64 }) := rfl

private theorem eval_cmp_sp_x9_sub4096 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc (.addSubExt .W64 .SUBS .xzr .sp .x9 .UXTX 0) { rb with sp := rb.sp - 4096#64 } =
      some (pc + 4#64, { rb with sp := rb.sp - 4096#64, pstate := subPState (rb.sp - 4096#64) rb.x9 }) := by
  dsimp only [evalPureInstr?, AtomSep.evalAddSubExtPure, extendVal]
  rw [BitVec.shiftLeft_zero]
  rfl

private theorem eval_str_xzr_sp (pc : BitVec 64) (rb : MachineRegs) :
    evalMemWrite? pc (.str .X64 .xzr (.Offset .sp 0#64)) rb =
      some (rb.sp + 0#64, leBytes64 0#64, pc + 4#64, rb) := rfl

/-- Inductive invariant stepper for `remPages + 1` remaining 4 KiB pages of the 4-instruction
    `x9` stack-probe loop (`sub sp, #0x1000; cmp sp, x9; str xzr, [sp]; b.ne loop`). -/
theorem step_probe_loop_body {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {loopOff : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : loopOff % 4 = 0)
    (hoff_bound : loopOff + 16 ≤ atom.bytes.length)
    (hoff_u64 : loopOff + 16 < 2 ^ 64)
    (hnone0 : relocSiteAt atom.relocs loopOff = none)
    (hnone1 : relocSiteAt atom.relocs (loopOff + 4) = none)
    (hnone2 : relocSiteAt atom.relocs (loopOff + 8) = none)
    (hnone3 : relocSiteAt atom.relocs (loopOff + 12) = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hw0 : word32OfBytesLE atom.bytes loopOff = 0xd14007ff#32)
    (hw1 : word32OfBytesLE atom.bytes (loopOff + 4) = 0xeb2963ff#32)
    (hw2 : word32OfBytesLE atom.bytes (loopOff + 8) = 0xf90003ff#32)
    (hw3 : word32OfBytesLE atom.bytes (loopOff + 12) = 0x54ffffa1#32) :
    ∀ (remPages cap : Nat) (rb : MachineRegs) (R : SepProp),
      rb.sp.toNat % 16 = 0 →
      4096 * (remPages + 1) ≤ cap →
      rb.x9 = rb.sp - BitVec.ofNat 64 (4096 * (remPages + 1)) →
      (let spFinal := rb.sp - BitVec.ofNat 64 (4096 * (remPages + 1))
       Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 16))
        (ctx ∗ regsOwn { rb with sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 4096 * (remPages + 1)) ∗
          ptsToUninit spFinal (4096 * (remPages + 1)) ∗ R) post) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 loopOff)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post
  | 0, cap, rb, R, hsp, hcap, hx9, hcont => by
    dsimp only at hcont
    have h4096 : 4096 * (0 + 1) = 4096 := rfl
    rw [h4096] at hcap hx9 hcont
    have hbv4096 : BitVec.ofNat 64 4096 = 4096#64 := rfl
    rw [hbv4096] at hx9 hcont
    have halloc :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) ⊢
        (⌜4096 ≤ rb.sp.toNat⌝ ∗
          (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - 4096#64) 4096 ∗
            (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R))) := by
      have hs := stackBelow_alloc (sp := rb.sp) hcap
      rw [hbv4096] at hs
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono_left _ hs))) ?_
      sep_cancel
    refine AtomSep.Reaches.mono_pre halloc (Reaches.pure_left fun _hsp_le => ?_)
    -- 1. sub sp, sp, #0x1000
    refine step_atom_pure_noReloc hctx hoff_align (by omega) hnone0 halign_atom
      (hw0 ▸ decode_sub_sp_page) (eval_sub_sp_page _ rb) ?_
    rw [pc_add_4 (by omega)]
    -- 2. cmp sp, x9
    let rb1 : MachineRegs :=
      { rb with sp := rb.sp - 4096#64, pstate := subPState (rb.sp - 4096#64) rb.x9 }
    refine step_atom_pure_noReloc hctx (by omega) (by omega) hnone1 halign_atom
      (hw1 ▸ decode_cmp_sp_x9) (eval_cmp_sp_x9_sub4096 _ rb) ?_
    rw [pc_add_4 (by omega), show (loopOff + 4) + 4 = loopOff + 8 by omega]
    -- 3. str xzr, [sp]
    have hsp1 : rb1.spAligned = true := spAligned_of_mod16 (mod16_sub_aligned hsp rfl)
    have hdec2 : Arm64.decode (word32OfBytesLE atom.bytes (loopOff + 8)) =
        some (.str .X64 .xzr (.Offset .sp 0#64)) := hw2 ▸ decode_str_xzr_sp
    have hchk2 : checkMemSPAligned (.str .X64 .xzr (.Offset .sp 0#64)) rb1 = true := hsp1
    refine step_atom_memWrite_uninit_prefix_noReloc hctx (by omega) (by omega) hnone2 halign_atom
      hdec2 hchk2 (eval_str_xzr_sp _ rb1) (BitVec.add_zero _)
      (show 8 ≤ 4096 by decide) ?_
    rw [pc_add_4 (by omega), show (loopOff + 8) + 4 = loopOff + 12 by omega]
    -- 4. b.ne loopOff (not taken because sp - 4096 == x9)
    let rb2 : MachineRegs :=
      { rb with sp := rb.sp - 4096#64, pstate := subPState (rb.sp - 4096#64) (rb.sp - 4096#64) }
    have hdec3 : Arm64.decode (word32OfBytesLE atom.bytes (loopOff + 12)) =
        some (.bCond .NE ((pl.atomAddr atom.id + BitVec.ofNat 64 loopOff) -
          (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12)))) := by
      rw [hw3, bne_back12_offset _ _ (by omega)]; exact decode_bne_back12
    have heval3 : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12))
        (.bCond .NE ((pl.atomAddr atom.id + BitVec.ofNat 64 loopOff) -
          (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12)))) rb1 =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 16), rb2) := by
      have hcond : ConditionHolds .NE rb1.pstate = false := by
        change ConditionHolds .NE (subPState (rb.sp - 4096#64) rb.x9) = false
        rw [hx9, AtomSep.conditionHolds_NE_subPState, bne_self_eq_false]
      have hrb_eq : rb1 = rb2 := by dsimp only [rb1, rb2]; rw [hx9]
      rw [AtomSep.evalPureInstr?_bCond, hcond, pc_add_4 hoff_u64,
        show (loopOff + 12) + 4 = loopOff + 16 by omega, hrb_eq]
      rfl
    refine step_atom_pure_noReloc hctx (by omega) hoff_bound hnone3 halign_atom hdec3 heval3 ?_
    have habs :
        (ctx ∗ regsOwn rb2 ∗
          ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
          (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) ⊢
        |==> (ctx ∗ regsOwn rb2 ∗
          StackBelow (rb.sp - 4096#64) (cap - 4096) ∗
          ptsToUninit (rb.sp - 4096#64) 4096 ∗ R) := by
      have ht := absorb_probe_touch (rb.sp - 4096#64) (totalLen := 4096) (by decide) (by decide)
      have hperm1 :
          (ctx ∗ regsOwn rb2 ∗
            ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
            ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
            (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) =
          ((ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
            ptsToUninit ((rb.sp - 4096#64) + 8#64) (4096 - 8)) ∗
            (ctx ∗ regsOwn rb2 ∗
              StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) := by
        change _ = ((ptsTo _ .full _ ∗ ptsToUninit _ 4088) ∗ _); sep_perm
      rw [hperm1]
      refine Entails.trans (sepConj_mono_left _ ht)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      sep_cancel
    exact AtomSep.Reaches.bupd_left habs hcont
  | k + 1, cap, rb, R, hsp, hcap, hx9, hcont => by
    dsimp only at hcont
    have hbv4096 : BitVec.ofNat 64 4096 = 4096#64 := rfl
    have halloc :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) ⊢
        (⌜cap ≤ rb.sp.toNat⌝ ∗
          (⌜4096 ≤ rb.sp.toNat⌝ ∗
            (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - 4096#64) 4096 ∗
              (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)))) := by
      have hb := stackBelow_sp_bound rb.sp cap
      have hs := stackBelow_alloc (sp := rb.sp) (by omega : 4096 ≤ cap)
      rw [hbv4096] at hs
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono_left _ (Entails.trans hb (AtomSep.sepConj_mono Entails.rfl hs))))) ?_
      sep_cancel
    refine AtomSep.Reaches.mono_pre halloc
      (Reaches.pure_left fun hcap_sp => Reaches.pure_left fun _hsp4096 => ?_)
    have hsp_le : 4096 * (k + 2) ≤ rb.sp.toNat := Nat.le_trans hcap hcap_sp
    -- 1. sub sp, sp, #0x1000
    refine step_atom_pure_noReloc hctx hoff_align (by omega) hnone0 halign_atom
      (hw0 ▸ decode_sub_sp_page) (eval_sub_sp_page _ rb) ?_
    rw [pc_add_4 (by omega)]
    -- 2. cmp sp, x9
    let rb1 : MachineRegs :=
      { rb with sp := rb.sp - 4096#64, pstate := subPState (rb.sp - 4096#64) rb.x9 }
    refine step_atom_pure_noReloc hctx (by omega) (by omega) hnone1 halign_atom
      (hw1 ▸ decode_cmp_sp_x9) (eval_cmp_sp_x9_sub4096 _ rb) ?_
    rw [pc_add_4 (by omega), show (loopOff + 4) + 4 = loopOff + 8 by omega]
    -- 3. str xzr, [sp]
    have hsp1_mod : (rb.sp - 4096#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
    have hsp1 : rb1.spAligned = true := spAligned_of_mod16 hsp1_mod
    have hdec2 : Arm64.decode (word32OfBytesLE atom.bytes (loopOff + 8)) =
        some (.str .X64 .xzr (.Offset .sp 0#64)) := hw2 ▸ decode_str_xzr_sp
    have hchk2 : checkMemSPAligned (.str .X64 .xzr (.Offset .sp 0#64)) rb1 = true := hsp1
    refine step_atom_memWrite_uninit_prefix_noReloc hctx (by omega) (by omega) hnone2 halign_atom
      hdec2 hchk2 (eval_str_xzr_sp _ rb1) (BitVec.add_zero _)
      (show 8 ≤ 4096 by decide) ?_
    rw [pc_add_4 (by omega), show (loopOff + 8) + 4 = loopOff + 12 by omega]
    -- 4. b.ne loopOff (taken because sp - 4096 != sp - 4096*(k+2))
    have hdec3 : Arm64.decode (word32OfBytesLE atom.bytes (loopOff + 12)) =
        some (.bCond .NE ((pl.atomAddr atom.id + BitVec.ofNat 64 loopOff) -
          (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12)))) := by
      rw [hw3, bne_back12_offset _ _ (by omega)]; exact decode_bne_back12
    have heval3 : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12))
        (.bCond .NE ((pl.atomAddr atom.id + BitVec.ofNat 64 loopOff) -
          (pl.atomAddr atom.id + BitVec.ofNat 64 (loopOff + 12)))) rb1 =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 loopOff, rb1) := by
      have hcond : ConditionHolds .NE rb1.pstate = true := by
        change ConditionHolds .NE (subPState (rb.sp - 4096#64) rb.x9) = true
        rw [hx9, AtomSep.conditionHolds_NE_subPState]
        exact sp1_bne_target rb.sp k hsp_le
      rw [AtomSep.evalPureInstr?_bCond, hcond]
      rfl
    refine step_atom_pure_noReloc hctx (by omega) hoff_bound hnone3 halign_atom hdec3 heval3 ?_
    -- Absorb touched 8 bytes back into `ptsToUninit (rb.sp - 4096#64) 4096`
    have habs :
        (ctx ∗ regsOwn rb1 ∗
          ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
          ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
          (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) ⊢
        |==> (ctx ∗ regsOwn rb1 ∗
          StackBelow rb1.sp (cap - 4096) ∗
          (ptsToUninit (rb.sp - 4096#64) 4096 ∗ R)) := by
      have ht := absorb_probe_touch (rb.sp - 4096#64) (totalLen := 4096) (by decide) (by decide)
      have hperm1 :
          (ctx ∗ regsOwn rb1 ∗
            ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
            ptsToUninit ((rb.sp - 4096#64) + 8#64) 4088 ∗
            (StackBelow (rb.sp - 4096#64) (cap - 4096) ∗ R)) =
          ((ptsTo (rb.sp - 4096#64) .full (leBytes64 0#64) ∗
            ptsToUninit ((rb.sp - 4096#64) + 8#64) (4096 - 8)) ∗
            (ctx ∗ regsOwn rb1 ∗
              StackBelow rb1.sp (cap - 4096) ∗ R)) := by
        change _ = ((ptsTo _ .full _ ∗ ptsToUninit _ 4088) ∗ _); sep_perm
      rw [hperm1]
      refine Entails.trans (sepConj_mono_left _ ht)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      sep_cancel
    refine AtomSep.Reaches.bupd_left habs ?_
    -- Apply inductive hypothesis for `k` remaining pages (`k + 1` pages from `rb1.sp`)
    have hx9_next : rb1.x9 = rb1.sp - BitVec.ofNat 64 (4096 * (k + 1)) := by
      dsimp only [rb1]
      rw [hx9, bv_sub_page_step rb.sp k hsp_le]
    refine step_probe_loop_body hctx hoff_align hoff_bound hoff_u64
      hnone0 hnone1 hnone2 hnone3 halign_atom hw0 hw1 hw2 hw3
      k (cap - 4096) rb1 (ptsToUninit (rb.sp - 4096#64) 4096 ∗ R)
      hsp1_mod (by omega) hx9_next ?_
    dsimp only [rb1]
    rw [bv_sub_page_step rb.sp k hsp_le]
    -- Merge `ptsToUninit spFinal (4096*(k+1)) ∗ ptsToUninit (rb.sp - 4096) 4096` into `4096*(k+2)`
    have hmerge :
        ptsToUninit (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (4096 * (k + 2)) =
        (ptsToUninit (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (4096 * (k + 1)) ∗
          ptsToUninit (rb.sp - 4096#64) 4096) := by
      have hu64 : 4096 * (k + 1) + 4096 ≤ 2 ^ 64 := by
        have := rb.sp.isLt; omega
      conv => lhs; arg 2; rw [show 4096 * (k + 2) = 4096 * (k + 1) + 4096 by omega]
      rw [ptsToUninit_add hu64, spFinal_add_pages rb.sp k hsp_le]
    have hcap_sub : cap - 4096 - 4096 * (k + 1) = cap - 4096 * (k + 2) := by omega
    rw [hcap_sub]
    have hpost_eq :
        (ctx ∗ regsOwn { rb with
            sp := rb.sp - BitVec.ofNat 64 (4096 * (k + 2)),
            pstate := subPState (rb.sp - BitVec.ofNat 64 (4096 * (k + 2)))
              (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) } ∗
          StackBelow (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (cap - 4096 * (k + 2)) ∗
          ptsToUninit (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (4096 * (k + 1)) ∗
          (ptsToUninit (rb.sp - 4096#64) 4096 ∗ R)) =
        (ctx ∗ regsOwn { rb with
            sp := rb.sp - BitVec.ofNat 64 (4096 * (k + 2)),
            pstate := subPState (rb.sp - BitVec.ofNat 64 (4096 * (k + 2)))
              (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) } ∗
          StackBelow (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (cap - 4096 * (k + 2)) ∗
          ptsToUninit (rb.sp - BitVec.ofNat 64 (4096 * (k + 2))) (4096 * (k + 2)) ∗ R) := by
      rw [hmerge]; sep_perm
    rw [hpost_eq]
    exact hcont

/-- Step the complete 5-instruction `x9` stack-probe loop (`sub x9, sp, #nPages, lsl #12` at `off`,
    followed by `sub sp, #0x1000; cmp sp, x9; str xzr, [sp]; b.ne -12` at `off + 4 .. off + 16`),
    clobbering ONLY `x9` and `pstate` while preserving all ABI/sret/callee-saved registers
    `x0..x8`, `x10..x30` and all SIMD registers `v0..v31`. -/
theorem step_probe_loop_x9 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off cap : Nat} {nPages : BitVec 12}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 4096 * nPages.toNat ≤ cap)
    (hpos : 1 ≤ nPages.toNat := by decide)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 20 ≤ atom.bytes.length := by atom_decide)
    (hoff_u64 : off + 20 < 2 ^ 64 := by atom_decide)
    (hnone0 : relocSiteAt atom.relocs off = none := by atom_decide)
    (hnone1 : relocSiteAt atom.relocs (off + 4) = none := by atom_decide)
    (hnone2 : relocSiteAt atom.relocs (off + 8) = none := by atom_decide)
    (hnone3 : relocSiteAt atom.relocs (off + 12) = none := by atom_decide)
    (hnone4 : relocSiteAt atom.relocs (off + 16) = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec0 : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.addSubImm .W64 .SUB .x9 .sp nPages true) := by atom_decide)
    (hw1 : word32OfBytesLE atom.bytes (off + 4) = 0xd14007ff#32 := by atom_decide)
    (hw2 : word32OfBytesLE atom.bytes (off + 8) = 0xeb2963ff#32 := by atom_decide)
    (hw3 : word32OfBytesLE atom.bytes (off + 12) = 0xf90003ff#32 := by atom_decide)
    (hw4 : word32OfBytesLE atom.bytes (off + 16) = 0x54ffffa1#32 := by atom_decide)
    (hcont :
      let spFinal := rb.sp - BitVec.ofNat 64 (4096 * nPages.toNat)
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 20))
        (ctx ∗ regsOwn { rb with x9 := spFinal, sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 4096 * nPages.toNat) ∗
          ptsToUninit spFinal (4096 * nPages.toNat) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have hlsl12 : (nPages.zeroExtend 64) <<< 12 = BitVec.ofNat 64 (4096 * nPages.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := nPages.isLt
    have hsh : nPages.toNat <<< 12 = 4096 * nPages.toNat := by
      rw [Nat.shiftLeft_eq]; omega
    omega
  have heval0 : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.addSubImm .W64 .SUB .x9 .sp nPages true) rb =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
        { rb with x9 := rb.sp - BitVec.ofNat 64 (4096 * nPages.toNat) }) := by
    dsimp only [evalPureInstr?, AtomSep.evalAddSubImmPure]
    rw [hlsl12]
    rfl
  refine step_atom_pure_noReloc hctx hoff_align (by omega) hnone0 halign_atom hdec0 heval0 ?_
  rw [pc_add_4 (by omega)]
  have hpages : (nPages.toNat - 1) + 1 = nPages.toNat := Nat.sub_add_cancel hpos
  refine step_probe_loop_body hctx (loopOff := off + 4)
    (by omega) (by omega) (by omega) hnone1 hnone2 hnone3 hnone4 halign_atom hw1 hw2 hw3 hw4
    (nPages.toNat - 1) cap { rb with x9 := rb.sp - BitVec.ofNat 64 (4096 * nPages.toNat) } R
    hsp (by omega) (by simp [hpages]) ?_
  dsimp only at hcont ⊢
  rw [hpages, show (off + 4) + 16 = off + 20 by omega]
  exact hcont

/-! ## 4. Concrete `0-sorry` Stack-Probe Instantiations on ML-KEM-768 & Kyber-1024 CodeAtoms -/

private theorem fast_len_ge {atom : CodeAtom} {n : Nat}
    (h : (AtomSep.Process.fastDropBytes (n - 1) atom.bytes).isEmpty = false := by rfl)
    (hn : 0 < n := by decide) :
    n ≤ atom.bytes.length := by
  rw [AtomSep.Process.fastDropBytes_eq_drop] at h
  cases hd : atom.bytes.drop (n - 1) with
  | nil => simp [hd] at h
  | cons _ _ =>
    have hlen := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hlen
    omega

private theorem fast_word32 {atom : CodeAtom} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off atom.bytes) = w := by rfl) :
    word32OfBytesLE atom.bytes off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem fast_decode_sub_sp_rem {atom : CodeAtom} {off : Nat} {w : BitVec 32}
    {imm12 : BitVec 12}
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB .sp .sp imm12 false) := by decide) :
    Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.addSubImm .W64 .SUB .sp .sp imm12 false) :=
  hw ▸ hdec

private theorem fast_decode_sub_x9_sp {atom : CodeAtom} {off : Nat} {w : BitVec 32}
    {nPages : BitVec 12}
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB .x9 .sp nPages true) := by decide) :
    Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.addSubImm .W64 .SUB .x9 .sp nPages true) :=
  hw ▸ hdec

/-- `mlkem768::incremental::validate_pk_bytes` (`+0x14 .. +0x1c`): 1-page inline stack probe. -/
theorem probe_validate_pk_bytes {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 4096 ≤ cap)
    (hcont : Reaches onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom.id + 0x1c#64)
      (ctx ∗ regsOwn { rb with sp := rb.sp - 4096#64 } ∗
        StackBelow (rb.sp - 4096#64) (cap - 4096) ∗
        ptsToUninit (rb.sp - 4096#64) 4096 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental17validate_pk_bytesAtom.id + 0x14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post :=
  step_probe_page (off := 0x14) hctx hsp hcap
    (hoff_align := rfl) (hoff_bound := fast_len_ge) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := hcont)

/-- `mlkem768::incremental::encapsulate2` (`+0x24 .. +0x34`): 1-page + `0x770` remainder probe (`6000` B). -/
theorem probe_encapsulate2 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 6000 ≤ cap)
    (hcont : Reaches onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id + 0x34#64)
      (ctx ∗ regsOwn { rb with sp := (rb.sp - 4096#64) - 0x770#64 } ∗
        StackBelow ((rb.sp - 4096#64) - 0x770#64) (cap - 6000) ∗
        ptsToUninit ((rb.sp - 4096#64) - 0x770#64) 0x770 ∗
        (ptsToUninit (rb.sp - 4096#64) 4096 ∗ R)) post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id + 0x24#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have hlen : 0x34 ≤ rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.bytes.length :=
    fast_len_ge
  refine step_probe_page (off := 0x24) hctx hsp (by omega)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := ?_)
  have hsp1 : (rb.sp - 4096#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  have hcap_eq : cap - 4096 - 1904 = cap - 6000 := by omega
  refine step_probe_rem (off := 0x2c) (imm12 := 0x770#12)
    (R := ptsToUninit (rb.sp - 4096#64) 4096 ∗ R) hctx hsp1 (by change 1904 ≤ cap - 4096; omega)
    (himm_ge8 := by decide) (himm_align := rfl)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hdec0 := fast_decode_sub_sp_rem (w := 0xd11dc3ff#32) fast_word32)
    (hw1 := fast_word32) (hcont := ?_)
  rw [show BitVec.ofNat 64 (0x2c + 8) = 0x34#64 from rfl,
    show BitVec.zeroExtend 64 0x770#12 = 0x770#64 from rfl,
    show (0x770#12).toNat = 1904 from rfl, hcap_eq]
  exact hcont

/-- `ind_cca::incremental::neon::encapsulate1_serialized` (`+0x2c .. +0x4c`): 4x unrolled page probes (`16384` B). -/
theorem probe_encapsulate1_serialized {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 16384 ≤ cap)
    (hcont :
      let sp1 := rb.sp - 4096#64
      let sp2 := sp1 - 4096#64
      let sp3 := sp2 - 4096#64
      let sp4 := sp3 - 4096#64
      Reaches onExit
        (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom.id + 0x4c#64)
        (ctx ∗ regsOwn { rb with sp := sp4 } ∗
          StackBelow sp4 (cap - 16384) ∗
          ptsToUninit sp4 4096 ∗
          (ptsToUninit sp3 4096 ∗ (ptsToUninit sp2 4096 ∗ (ptsToUninit sp1 4096 ∗ R)))) post) :
    Reaches onExit
      (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom.id + 0x2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have hlen : 0x4c ≤ rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom.bytes.length :=
    fast_len_ge
  have hsp1 : (rb.sp - 4096#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  have hsp2 : ((rb.sp - 4096#64) - 4096#64).toNat % 16 = 0 := mod16_sub_aligned hsp1 rfl
  have hsp3 : (((rb.sp - 4096#64) - 4096#64) - 4096#64).toNat % 16 = 0 := mod16_sub_aligned hsp2 rfl
  have hcap_eq : cap - 4096 - 4096 - 4096 - 4096 = cap - 16384 := by omega
  refine step_probe_page (off := 0x2c) hctx hsp (by omega)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := ?_)
  refine step_probe_page (off := 0x34) hctx hsp1 (by omega)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := ?_)
  refine step_probe_page (off := 0x3c) hctx hsp2 (by omega)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := ?_)
  refine step_probe_page (off := 0x44) hctx hsp3 (by omega)
    (hoff_align := rfl) (hoff_bound := by omega) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (halign_atom := rfl)
    (hw0 := fast_word32) (hw1 := fast_word32) (hcont := ?_)
  simpa only [hcap_eq] using hcont

/-- `ind_cca::incremental::neon::decapsulate_compressed_key` (`+0x2c .. +0x40`): 6-page `x9` probe loop (`24576` B). -/
theorem probe_decapsulate_compressed_key {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 24576 ≤ cap)
    (hcont :
      let spFinal := rb.sp - 24576#64
      Reaches onExit
        (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom.id + 0x40#64)
        (ctx ∗ regsOwn { rb with x9 := spFinal, sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 24576) ∗
          ptsToUninit spFinal 24576 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom.id + 0x2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post :=
  step_probe_loop_x9 (off := 0x2c) (nPages := 6#12) hctx hsp hcap
    (hoff_align := rfl) (hoff_bound := fast_len_ge) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (hnone2 := rfl) (hnone3 := rfl) (hnone4 := rfl)
    (halign_atom := rfl)
    (hdec0 := fast_decode_sub_x9_sp (w := 0xd1401be9#32) fast_word32)
    (hw1 := fast_word32) (hw2 := fast_word32) (hw3 := fast_word32) (hw4 := fast_word32)
    (hcont := hcont)

/-- `ind_cca::incremental::neon::generate_keypair_compressed` (`+0x2c .. +0x40`): 7-page `x9` probe loop (`28672` B). -/
theorem probe_generate_keypair_compressed {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 28672 ≤ cap)
    (hcont :
      let spFinal := rb.sp - 28672#64
      Reaches onExit
        (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom.id + 0x40#64)
        (ctx ∗ regsOwn { rb with x9 := spFinal, sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 28672) ∗
          ptsToUninit spFinal 28672 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom.id + 0x2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post :=
  step_probe_loop_x9 (off := 0x2c) (nPages := 7#12) hctx hsp hcap
    (hoff_align := rfl) (hoff_bound := fast_len_ge) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (hnone2 := rfl) (hnone3 := rfl) (hnone4 := rfl)
    (halign_atom := rfl)
    (hdec0 := fast_decode_sub_x9_sp (w := 0xd1401fe9#32) fast_word32)
    (hw1 := fast_word32) (hw2 := fast_word32) (hw3 := fast_word32) (hw4 := fast_word32)
    (hcont := hcont)

/-- `ind_cca::instantiations::neon::kyber_encapsulate` (`+0x2c .. +0x40`): 8-page `x9` probe loop (`32768` B). -/
theorem probe_kyber_encapsulate {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 32768 ≤ cap)
    (hcont :
      let spFinal := rb.sp - 32768#64
      Reaches onExit
        (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom.id + 0x40#64)
        (ctx ∗ regsOwn { rb with x9 := spFinal, sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 32768) ∗
          ptsToUninit spFinal 32768 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom.id + 0x2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post :=
  step_probe_loop_x9 (off := 0x2c) (nPages := 8#12) hctx hsp hcap
    (hoff_align := rfl) (hoff_bound := fast_len_ge) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (hnone2 := rfl) (hnone3 := rfl) (hnone4 := rfl)
    (halign_atom := rfl)
    (hdec0 := fast_decode_sub_x9_sp (w := 0xd14023e9#32) fast_word32)
    (hw1 := fast_word32) (hw2 := fast_word32) (hw3 := fast_word32) (hw4 := fast_word32)
    (hcont := hcont)

/-- `ind_cca::instantiations::neon::kyber_decapsulate` (`+0x2c .. +0x40`): 8-page `x9` probe loop (`32768` B). -/
theorem probe_kyber_decapsulate {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {pl : LinkPlacement} {cap : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 32768 ≤ cap)
    (hcont :
      let spFinal := rb.sp - 32768#64
      Reaches onExit
        (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom.id + 0x40#64)
        (ctx ∗ regsOwn { rb with x9 := spFinal, sp := spFinal, pstate := subPState spFinal spFinal } ∗
          StackBelow spFinal (cap - 32768) ∗
          ptsToUninit spFinal 32768 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom.id + 0x2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post :=
  step_probe_loop_x9 (off := 0x2c) (nPages := 8#12) hctx hsp hcap
    (hoff_align := rfl) (hoff_bound := fast_len_ge) (hoff_u64 := by decide)
    (hnone0 := rfl) (hnone1 := rfl) (hnone2 := rfl) (hnone3 := rfl) (hnone4 := rfl)
    (halign_atom := rfl)
    (hdec0 := fast_decode_sub_x9_sp (w := 0xd14023e9#32) fast_word32)
    (hw1 := fast_word32) (hw2 := fast_word32) (hw3 := fast_word32) (hw4 := fast_word32)
    (hcont := hcont)

end LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
