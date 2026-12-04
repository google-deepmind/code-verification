/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli` 3-Slice `<[&[u8]] as Concat<u8>>::concat` Contract (`Cli.ParseConcat`)

Proves `0-sorry` 3-slice (`cli_slice_concat3_atom_ok`) `AbiCallOk` contract for `cliSliceConcatAtom`
(`124i`) and re-exports `Cli.ParseConcat2` (`cli_slice_concat2_atom_ok`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseConcat

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit ptsToUninit_zero ptsToUninit_add
  bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom optAllocPhysCost optAllocSlotsCost CliExactByteVecOwn
  cliExactByteVecOwn_to_vec max_malloc_req_lt_pow63 bit63_false_of_lt_pow63
  ofNat64_ne_zero ofNat64_add ofNat64_sub readSlice_leBytes64_pair
  ldp_pair_fst ldp_pair_snd reaches_pull_pure_4 name_alloc_ptr
  pack_exact_sret ptsTo_opt_merge optCost_eq
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_leBytes64_pair

/-! ## 3-Slice Concatenation (`cliSliceConcat3Spec`) -/

@[expose] def cliSliceConcat3ExactSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length + s2.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧ tot ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    CliExactByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

@[expose] def cliSliceConcat3Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := (cliSliceConcat3ExactSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
    physAvail slotsAvail allocStackNeed).pre
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    RustVecU8Own block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

theorem cliSliceConcat3Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 p2 : BitVec 64)
    (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa asn : Nat) :
    (cliSliceConcat3Spec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cliSliceConcat3Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sret slicesPtr p0 p1 p2 : BitVec 64)
    (dqArr dq0 dq1 dq2 : Dfrac) (s0 s1 s2 : List (BitVec 8)) (pa sa asn : Nat) :
    (cliSliceConcat3Spec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
private theorem slice_concat3_z0_z1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hz0 : s0.length = 0) (hz1 : s1.length = 0)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hpl.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hpl.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc2 := hpl.no_veneers cliSliceConcatAtom.id 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat3ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl48, _hp0_bnd, _hp1_bnd, hp2_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  let tot := s0.length + s1.length + s2.length
  have htot63 : tot < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : tot < 2 ^ 64 := by omega
  have hmov1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  sym_stack_alloc 96
  by_cases htot0 : s0.length + s1.length + s2.length = 0
  · have hs0 : s0 = [] := List.eq_nil_of_length_eq_zero hz0
    have hs1 : s1 = [] := List.eq_nil_of_length_eq_zero hz1
    have hs2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0 hs1 hs2
    sym_steps; rw [hx2]; sym_steps; sym_stack_free
    simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; rw [hmov1]
    have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0) (bufPtr := 1#64) (bs := [])
      hsret24 (by decide) (by decide) (by decide)
    simp only [List.length_nil, ↓reduceIte] at hpack
    refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
  · rw [(optCost_eq (by omega) htot0).1] at hphys; rw [(optCost_eq (by omega) htot0).2] at hslots
    sym_steps; sym_branch hbr_ovf1
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf1; omega
    · sym_steps; rw [hx2]; sym_steps
      have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
          BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
      rw [hadd01]; sym_branch hbr_ovf2
      · exfalso
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : s0.length + s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf2; omega
      · have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
            BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; congr 1; omega
        rw [hadd012]; sym_branch hbr_tbz
        · sym_steps; have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
          sym_branch hbr_z
          · exfalso; exact htot_ne (by simpa using hbr_z)
          · sym_call hshim; sym_steps
            have htot_toNat : (BitVec.ofNat 64 tot).toNat = tot := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
            have hpure_alloc : 1 ≤ (BitVec.ofNat 64 tot).toNat ∧ (BitVec.ofNat 64 tot).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 tot).toNat ∧
                mallocPhysCost (BitVec.ofNat 64 tot).toNat ≤ physAvail ∧
                mallocSlotsCost (BitVec.ofNat 64 tot).toNat ≤ slotsAvail := by
              rw [htot_toNat]; exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
            sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
            obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
            rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [htot_toNat] at hnew_bnd ⊢
            sym_steps; sym_branch hbr_oom
            · exfalso; exact hnew_ne (by simpa using hbr_oom)
            · sym_steps; sym_branch hbr_hi0
              · exfalso
                simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                  Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
              · sym_steps
                have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hs0_eq : s0 = [] := List.eq_nil_of_length_eq_zero hz0
                have hs1_eq : s1 = [] := List.eq_nil_of_length_eq_zero hz1
                have hz2 : s2.length ≠ 0 := by omega
                have htot_s2 : tot = s2.length := by dsimp [tot]; omega
                rw [hs0_eq, List.length_nil, List.nil_append]; sym_steps; sym_branch hbr_hi1
                · exfalso
                  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                    Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi1; omega
                · rw [hs1_eq, List.length_nil, List.nil_append]; sym_steps; sym_branch hbr_hi2
                  · exfalso; rw [htot_s2] at hbr_hi2
                    simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi2; omega
                  · have hne2 : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 (by omega)
                    sym_branch hbr_z2
                    · exfalso; exact hne2 (by simpa using hbr_z2)
                    · sym_steps
                      have hmc2_pure : s2.length = (BitVec.ofNat 64 s2.length).toNat ∧
                          buf.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 ∧
                          p2.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 :=
                        ⟨hs2_nat.symm, by rw [hs2_nat, ← htot_s2]; exact hnew_bnd,
                          by rw [hs2_nat]; exact hp2_bnd⟩
                      rw [show ptsToUninit buf tot =
                        ptsToUninit buf (BitVec.ofNat 64 s2.length).toNat by rw [htot_s2, hs2_nat]]
                      have hmc2 := hmemcpy dq2 s2
                      sym_call hmc2; sym_steps; rw [← htot_s2]
                      sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                      rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                      have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                        (bufPtr := buf) (bs := s2) hsret24 (by omega) hnew_ne (by omega)
                      simp only [← htot_s2, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                      refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
        · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat3_z0_nz1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hz0 : s0.length = 0) (hz1 : s1.length ≠ 0)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hpl.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hpl.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc1 := hpl.no_veneers cliSliceConcatAtom.id 0xe0
  have hven_mc2 := hpl.no_veneers cliSliceConcatAtom.id 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat3ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl48, _hp0_bnd, hp1_bnd, hp2_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  let tot := s0.length + s1.length + s2.length
  have htot0 : s0.length + s1.length + s2.length ≠ 0 := by omega
  have htot63 : tot < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : tot < 2 ^ 64 := by omega
  rw [(optCost_eq (by omega) htot0).1] at hphys; rw [(optCost_eq (by omega) htot0).2] at hslots
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf1
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf1; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_ovf2
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s0.length + s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf2; omega
    · have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
          BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; congr 1; omega
      rw [hadd012]; sym_branch hbr_tbz
      · sym_steps; have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
        sym_branch hbr_z
        · exfalso; exact htot_ne (by simpa using hbr_z)
        · sym_call hshim; sym_steps
          have htot_toNat : (BitVec.ofNat 64 tot).toNat = tot := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc : 1 ≤ (BitVec.ofNat 64 tot).toNat ∧ (BitVec.ofNat 64 tot).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 tot).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 tot).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 tot).toNat ≤ slotsAvail := by
            rw [htot_toNat]; exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [htot_toNat] at hnew_bnd ⊢; dsimp only [tot] at hnew_bnd
          sym_steps; sym_branch hbr_oom
          · exfalso; exact hnew_ne (by simpa using hbr_oom)
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps
              have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs0_eq : s0 = [] := List.eq_nil_of_length_eq_zero hz0
              have htot_eq12 : tot = s1.length + s2.length := by dsimp [tot]; omega
              rw [htot_eq12, ptsToUninit_add (addr := buf) (m := s1.length) (n := s2.length) (by omega),
                ← htot_eq12, hs0_eq, List.length_nil, List.nil_append]
              sym_steps; sym_branch hbr_hi1
              · exfalso
                simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                  Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi1; omega
              · have hne1 : BitVec.ofNat 64 s1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                sym_branch hbr_z1
                · exfalso; exact hne1 (by simpa using hbr_z1)
                · sym_steps
                  have hmc1_pure : s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                      buf.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                      p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                    ⟨hs1_nat.symm, by rw [hs1_nat]; omega, by rw [hs1_nat]; exact hp1_bnd⟩
                  rw [show ptsToUninit buf s1.length =
                    ptsToUninit buf (BitVec.ofNat 64 s1.length).toNat by rw [hs1_nat]]
                  have hmc1 := hmemcpy dq1 s1
                  sym_call hmc1; sym_steps
                  have hsub2 : BitVec.ofNat 64 tot - BitVec.ofNat 64 s1.length =
                      BitVec.ofNat 64 s2.length := by
                    rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                  rw [hsub2]; sym_branch hbr_hi2
                  · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi2; omega
                  · by_cases hz2 : s2.length = 0
                    · have hs2_eq : s2 = [] := List.eq_nil_of_length_eq_zero hz2
                      have htot_s1 : tot = s1.length := by dsimp [tot]; omega
                      rw [hs2_eq, List.length_nil, ptsToUninit_zero, List.append_nil]
                      sym_steps; rw [← htot_s1]
                      sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                      rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                      have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                        (bufPtr := buf) (bs := s1) hsret24 (by omega) hnew_ne (by omega)
                      simp only [← htot_s1, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                      refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
                    · have hne2 : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 (by omega)
                      sym_branch hbr_z2
                      · exfalso; exact hne2 (by simpa using hbr_z2)
                      · sym_steps
                        have hdst2_bnd : (buf + BitVec.ofNat 64 s1.length).toNat + s2.length ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_add, hs1_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                        have hmc2_pure : s2.length = (BitVec.ofNat 64 s2.length).toNat ∧
                            (buf + BitVec.ofNat 64 s1.length).toNat +
                              (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 ∧
                            p2.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 :=
                          ⟨hs2_nat.symm, by rw [hs2_nat]; exact hdst2_bnd, by rw [hs2_nat]; exact hp2_bnd⟩
                        rw [show ptsToUninit (buf + BitVec.ofNat 64 s1.length) s2.length =
                          ptsToUninit (buf + BitVec.ofNat 64 s1.length) (BitVec.ofNat 64 s2.length).toNat
                          by rw [hs2_nat]]
                        have hmc2 := hmemcpy dq2 s2
                        sym_call hmc2; sym_steps
                        have htot_s12 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s2.length =
                            BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; congr 1; dsimp [tot]; omega
                        rw [htot_s12]; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                        rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                        have hmerge := ptsTo_opt_merge (a := s1) (b := s2) (buf := buf) (by omega)
                        have hlen12 : (s1 ++ s2).length = tot := by rw [List.length_append]; dsimp [tot]; omega
                        have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                          (bufPtr := buf) (bs := s1 ++ s2) hsret24
                          (by rw [hlen12]; exact htot63) hnew_ne (by rw [hlen12]; exact hnew_bnd)
                        simp only [hlen12, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                        refine Entails.trans ?_ (bupd_intro _)
                        sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat3_nz0_z1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hz0 : s0.length ≠ 0) (hz1 : s1.length = 0)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hpl.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hpl.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc0 := hpl.no_veneers cliSliceConcatAtom.id 0xa8
  have hven_mc2 := hpl.no_veneers cliSliceConcatAtom.id 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat3ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl48, hp0_bnd, _hp1_bnd, hp2_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  let tot := s0.length + s1.length + s2.length
  have htot0 : s0.length + s1.length + s2.length ≠ 0 := by omega
  have htot63 : tot < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : tot < 2 ^ 64 := by omega
  rw [(optCost_eq (by omega) htot0).1] at hphys; rw [(optCost_eq (by omega) htot0).2] at hslots
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf1
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf1; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_ovf2
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s0.length + s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf2; omega
    · have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
          BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; congr 1; omega
      rw [hadd012]; sym_branch hbr_tbz
      · sym_steps; have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
        sym_branch hbr_z
        · exfalso; exact htot_ne (by simpa using hbr_z)
        · sym_call hshim; sym_steps
          have htot_toNat : (BitVec.ofNat 64 tot).toNat = tot := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc : 1 ≤ (BitVec.ofNat 64 tot).toNat ∧ (BitVec.ofNat 64 tot).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 tot).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 tot).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 tot).toNat ≤ slotsAvail := by
            rw [htot_toNat]; exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [htot_toNat] at hnew_bnd ⊢; dsimp only [tot] at hnew_bnd
          sym_steps; sym_branch hbr_oom
          · exfalso; exact hnew_ne (by simpa using hbr_oom)
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps
              have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs1_eq : s1 = [] := List.eq_nil_of_length_eq_zero hz1
              have htot_eq02 : tot = s0.length + s2.length := by dsimp [tot]; omega
              rw [htot_eq02, ptsToUninit_add (addr := buf) (m := s0.length) (n := s2.length) (by omega),
                ← htot_eq02]
              have hne0 : BitVec.ofNat 64 s0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
              sym_branch hbr_z0
              · exfalso; exact hne0 (by simpa using hbr_z0)
              · sym_steps
                have hmc0_pure : s0.length = (BitVec.ofNat 64 s0.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 ∧
                    p0.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 :=
                  ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
                rw [show ptsToUninit buf s0.length =
                  ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
                have hmc0 := hmemcpy dq0 s0
                sym_call hmc0; sym_steps; rw [hs1_eq, List.length_nil, List.append_nil]
                have hsub2 : BitVec.ofNat 64 tot - BitVec.ofNat 64 s0.length =
                    BitVec.ofNat 64 s2.length := by
                  rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                rw [hsub2]; sym_branch hbr_hi1
                · exfalso
                  simp only [BitVec.lt_def, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi1
                  change s2.length < 0 at hbr_hi1; omega
                · sym_steps; rw [hsub2]; sym_branch hbr_hi2
                  · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi2; omega
                  · by_cases hz2 : s2.length = 0
                    · have hs2_eq : s2 = [] := List.eq_nil_of_length_eq_zero hz2
                      have htot_s0 : tot = s0.length := by dsimp [tot]; omega
                      rw [hs2_eq, List.length_nil, ptsToUninit_zero, List.append_nil]
                      sym_steps; rw [← htot_s0]
                      sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                      rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                      have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                        (bufPtr := buf) (bs := s0) hsret24 (by omega) hnew_ne (by omega)
                      simp only [← htot_s0, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                      refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
                    · have hne2 : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 (by omega)
                      sym_branch hbr_z2
                      · exfalso; exact hne2 (by simpa using hbr_z2)
                      · sym_steps
                        have hdst2_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s2.length ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                        have hmc2_pure : s2.length = (BitVec.ofNat 64 s2.length).toNat ∧
                            (buf + BitVec.ofNat 64 s0.length).toNat +
                              (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 ∧
                            p2.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 :=
                          ⟨hs2_nat.symm, by rw [hs2_nat]; exact hdst2_bnd, by rw [hs2_nat]; exact hp2_bnd⟩
                        rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s2.length =
                          ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s2.length).toNat
                          by rw [hs2_nat]]
                        have hmc2 := hmemcpy dq2 s2
                        sym_call hmc2; sym_steps
                        have htot_s02 : BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s2.length =
                            BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; congr 1; dsimp [tot]; omega
                        rw [htot_s02]; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                        rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                        have hmerge := ptsTo_opt_merge (a := s0) (b := s2) (buf := buf) (by omega)
                        have hlen02 : (s0 ++ s2).length = tot := by rw [List.length_append]; dsimp [tot]; omega
                        have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                          (bufPtr := buf) (bs := s0 ++ s2) hsret24
                          (by rw [hlen02]; exact htot63) hnew_ne (by rw [hlen02]; exact hnew_bnd)
                        simp only [hlen02, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                        refine Entails.trans ?_ (bupd_intro _)
                        sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat3_nz0_nz1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hz0 : s0.length ≠ 0) (hz1 : s1.length ≠ 0)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hpl.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hpl.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc0 := hpl.no_veneers cliSliceConcatAtom.id 0xa8
  have hven_mc1 := hpl.no_veneers cliSliceConcatAtom.id 0xe0
  have hven_mc2 := hpl.no_veneers cliSliceConcatAtom.id 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat3ExactSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl48, hp0_bnd, hp1_bnd, hp2_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  let tot := s0.length + s1.length + s2.length
  have htot0 : s0.length + s1.length + s2.length ≠ 0 := by omega
  have htot63 : tot < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : tot < 2 ^ 64 := by omega
  rw [(optCost_eq (by omega) htot0).1] at hphys; rw [(optCost_eq (by omega) htot0).2] at hslots
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf1
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf1; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_ovf2
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s0.length + s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf2; omega
    · have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
          BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; congr 1; omega
      rw [hadd012]; sym_branch hbr_tbz
      · sym_steps; have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
        sym_branch hbr_z
        · exfalso; exact htot_ne (by simpa using hbr_z)
        · sym_call hshim; sym_steps
          have htot_toNat : (BitVec.ofNat 64 tot).toNat = tot := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc : 1 ≤ (BitVec.ofNat 64 tot).toNat ∧ (BitVec.ofNat 64 tot).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 tot).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 tot).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 tot).toNat ≤ slotsAvail := by
            rw [htot_toNat]; exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [htot_toNat] at hnew_bnd ⊢; dsimp only [tot] at hnew_bnd
          sym_steps; sym_branch hbr_oom
          · exfalso; exact hnew_ne (by simpa using hbr_oom)
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps
              have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have htot_eq : tot = s0.length + (s1.length + s2.length) := by dsimp [tot]; omega
              rw [htot_eq, ptsToUninit_add (addr := buf) (m := s0.length) (n := s1.length + s2.length) (by omega),
                ptsToUninit_add (addr := buf + BitVec.ofNat 64 s0.length) (m := s1.length) (n := s2.length) (by omega),
                ← htot_eq]
              have hne0 : BitVec.ofNat 64 s0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
              sym_branch hbr_z0
              · exfalso; exact hne0 (by simpa using hbr_z0)
              · sym_steps
                have hmc0_pure : s0.length = (BitVec.ofNat 64 s0.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 ∧
                    p0.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 :=
                  ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
                rw [show ptsToUninit buf s0.length =
                  ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
                have hmc0 := hmemcpy dq0 s0
                sym_call hmc0; sym_steps
                have hsub1 : BitVec.ofNat 64 tot - BitVec.ofNat 64 s0.length =
                    BitVec.ofNat 64 (s1.length + s2.length) := by
                  rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                rw [hsub1]; sym_branch hbr_hi1
                · exfalso
                  simp only [BitVec.lt_def, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : s1.length + s2.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi1; omega
                · have hne1 : BitVec.ofNat 64 s1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                  sym_branch hbr_z1
                  · exfalso; exact hne1 (by simpa using hbr_z1)
                  · sym_steps
                    have hdst1_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s1.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                    have hmc1_pure : s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                        (buf + BitVec.ofNat 64 s0.length).toNat +
                          (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                        p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                      ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd, by rw [hs1_nat]; exact hp1_bnd⟩
                    rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length =
                      ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s1.length).toNat
                      by rw [hs1_nat]]
                    have hmc1 := hmemcpy dq1 s1
                    sym_call hmc1; sym_steps
                    rw [ofNat64_add (by omega : s0.length + s1.length < 2 ^ 64)]
                    have hsub2 : BitVec.ofNat 64 tot - BitVec.ofNat 64 (s0.length + s1.length) =
                        BitVec.ofNat 64 s2.length := by
                      rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                    rw [hsub2]; sym_branch hbr_hi2
                    · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi2; omega
                    · by_cases hz2 : s2.length = 0
                      · have hs2_eq : s2 = [] := List.eq_nil_of_length_eq_zero hz2
                        have htot_s01 : tot = s0.length + s1.length := by dsimp [tot]; omega
                        rw [hs2_eq, List.length_nil, ptsToUninit_zero, List.append_nil]
                        sym_steps; rw [← htot_s01]
                        sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                        rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                        have hmerge := ptsTo_opt_merge (a := s0) (b := s1) (buf := buf) (by omega)
                        have hlen01 : (s0 ++ s1).length = tot := by rw [List.length_append]; dsimp [tot]; omega
                        have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                          (bufPtr := buf) (bs := s0 ++ s1) hsret24
                          (by rw [hlen01]; exact htot63) hnew_ne (by rw [hlen01]; exact hnew_bnd)
                        simp only [hlen01, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                        refine Entails.trans ?_ (bupd_intro _)
                        sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
                      · have hne2 : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 (by omega)
                        sym_branch hbr_z2
                        · exfalso; exact hne2 (by simpa using hbr_z2)
                        · sym_steps
                          have ha_assoc : ∀ p : BitVec 64,
                              p + BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s1.length =
                                p + BitVec.ofNat 64 (s0.length + s1.length) := by
                            intro p; rw [BitVec.add_assoc, ofNat64_add (by omega)]
                          rw [ha_assoc]
                          have hs01_nat : (BitVec.ofNat 64 (s0.length + s1.length)).toNat =
                              s0.length + s1.length := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hdst2_bnd : (buf + BitVec.ofNat 64 (s0.length + s1.length)).toNat +
                              s2.length ≤ 2 ^ 64 := by
                            rw [BitVec.toNat_add, hs01_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                          have hmc2_pure : s2.length = (BitVec.ofNat 64 s2.length).toNat ∧
                              (buf + BitVec.ofNat 64 (s0.length + s1.length)).toNat +
                                (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 ∧
                              p2.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 :=
                            ⟨hs2_nat.symm, by rw [hs2_nat]; exact hdst2_bnd, by rw [hs2_nat]; exact hp2_bnd⟩
                          rw [show ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length)) s2.length =
                            ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length))
                              (BitVec.ofNat 64 s2.length).toNat by rw [hs2_nat]]
                          have hmc2 := hmemcpy dq2 s2
                          sym_call hmc2; sym_steps
                          have htot_s012 : BitVec.ofNat 64 (s0.length + s1.length) +
                              BitVec.ofNat 64 s2.length = BitVec.ofNat 64 tot := by rw [ofNat64_add htot64]
                          rw [htot_s012]; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                          rw [(optCost_eq (by omega) htot0).1, (optCost_eq (by omega) htot0).2]
                          have hmerge01 := ptsTo_opt_merge (a := s0) (b := s1) (buf := buf) (by omega)
                          have hmerge012 : (ptsTo buf .full (s0 ++ s1) ∗
                              ptsTo (buf + BitVec.ofNat 64 (s0.length + s1.length)) .full s2) ⊢
                              ptsTo buf .full (s0 ++ s1 ++ s2) := by
                            have hl : (s0 ++ s1).length = s0.length + s1.length := List.length_append
                            rw [← hl]
                            exact ptsTo_opt_merge (a := s0 ++ s1) (b := s2) (buf := buf) (by rw [hl]; omega)
                          have hlen012 : (s0 ++ s1 ++ s2).length = tot := by
                            simp only [List.length_append]; rfl
                          have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0)
                            (bufPtr := buf) (bs := s0 ++ s1 ++ s2) hsret24
                            (by rw [hlen012]; exact htot63) hnew_ne (by rw [hlen012]; exact hnew_bnd)
                          simp only [hlen012, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                          refine Entails.trans ?_ (bupd_intro _)
                          sep_rw [hmerge01]; sep_rw [hmerge012]; sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

theorem cli_slice_concat3_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3Spec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hexact : AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
    by_cases hz0 : s0.length = 0 <;> by_cases hz1 : s1.length = 0
    · exact slice_concat3_z0_z1_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail hz0 hz1 hpl hctx hrt hm
    · exact slice_concat3_z0_nz1_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail hz0 hz1 hpl hctx hrt hm
    · exact slice_concat3_nz0_z1_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail hz0 hz1 hpl hctx hrt hm
    · exact slice_concat3_nz0_nz1_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail hz0 hz1 hpl hctx hrt hm
  refine AbiCallOk.conseq
    (spec := cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2
      s0 s1 s2 physAvail slotsAvail m.mallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hexact
  dsimp only [cliSliceConcat3ExactSpec, cliSliceConcat3Spec]
  sep_rw [cliExactByteVecOwn_to_vec]; exact Entails.rfl

end LibsignalBinary.Proofs.Cli.ParseConcat
