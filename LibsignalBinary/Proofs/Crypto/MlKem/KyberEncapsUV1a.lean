/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# SIMD-Preserving `memcpy` & `ser11` Loop Setup (`+0x82f4 .. +0x839c`) (`KyberEncapsUV1a`)

1. Derives `memcpyUninitSimdSpec` (`145 ≤ srcBs.length ≤ 4096`) and `kyberCtx_memcpy_uninit_simd_ok`
   from `KyberDecapsUV0b.kyberCtx_memcpy_uninit_simd_ok`.
2. Verifies `kyberEncapsNeonAtom` `+0x82f4 .. +0x839c` (`step_enc_ser11_init`): copies `u0..u3`
   (`2048` B) from `spF + 0x70e0` to `spF + 0x3260`, loads `.rodata` bit-packing masks into
   `v8..v12`, and spills the four `compress_11` SIMD constants to `spF + 0x970 .. 0x9a0`
   (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow
  pers_dup ptsTo ptsTo_append ptsToUninit regsOwn sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cst8_off138Atom cst8_off138AtomId cst8_off140Atom cst8_off140AtomId
  cst8_off148Atom cst8_off148AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst8_off138_word64 cst8_off140_word64 cst8_off148_word64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (poly16Bytes poly16Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom
  roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon ctx_rodata spF_off_bnd bind_regs_at merge_uninit_sp enter_enc_subAtom exit_enc_subAtom
)

/-! ## 1. SIMD-Preserving `memcpy` Contract (`145 ≤ srcBs.length ≤ 4096`) -/

/-- `memcpy` contract for `145 ≤ srcBs.length ≤ 4096` preserving full 128-bit `rb'.simd = rb.simd`. -/
@[expose] def memcpyUninitSimdSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜145 ≤ srcBs.length ∧ srcBs.length ≤ 4096 ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x1 dq srcBs ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝

#derive_abi_frames memcpyUninitSimdSpec

theorem kyberCtx_memcpy_uninit_simd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Kyber1024LoadedCtx pl) (memcpyUninitSimdSpec dq srcBs) := by
  refine AbiCallOk.conseq (spec := KyberDecapsUV0b.memcpyUninitSimdSpec dq srcBs)
    (Nat.le_refl 0) (fun rb => ?_)
    (fun _ _ => by dsimp only [memcpyUninitSimdSpec, KyberDecapsUV0b.memcpyUninitSimdSpec]; exact Entails.rfl)
    (KyberDecapsUV0b.kyberCtx_memcpy_uninit_simd_ok hpl dq srcBs)
  dsimp only [memcpyUninitSimdSpec, KyberDecapsUV0b.memcpyUninitSimdSpec]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  exact AtomSep.pure_sepConj_intro_left ⟨h3, by omega, h2, h4, h5⟩ (by sep_perm)

/-! ## 2. `ser11` Row Invariant & Loop Setup (`+0x82f4 .. +0x839c`) -/

@[expose] def EncSer11RowRegs (spF : BitVec 64) (row : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x19 = spF + 0x2a30#64 ∧
  rb.x20 = spF + 0x3260#64 ∧
  rb.x22 = spF + 0x70e0#64 ∧
  rb.x23 = BitVec.ofNat 64 row ∧
  rb.x24 = spF + 0x7ae0#64 ∧
  rb.x25 = 0x160#64 ∧
  rb.x26 = spF + 0x7e50#64 ∧
  rb.x27 = spF + 0x5a70#64 ∧
  rb.x29 = spF + 0x8120#64 ∧
  rb.simd.v8 = 0x0000000000000000ffff000000000000#128 ∧
  rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128 ∧
  rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128 ∧
  rb.simd.v11 = 0x0000000000000000fffffffe00000000#128 ∧
  rb.simd.v12 = 0x00000000000000000007040100060300#128

@[expose] def ser11ConstSpills (spF : BitVec 64) : SepProp :=
  ptsTo (spF + 0x970#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
  ptsTo (spF + 0x980#64) .full (leBytes128 (dup4x32 1664#32)) ∗
  ptsTo (spF + 0x990#64) .full (leBytes128 (dup4x32 0x07fff800#32)) ∗
  ptsTo (spF + 0x9a0#64) .full (leBytes128 (dup8x16 3329#16))

private def encUCopyPrepBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x82f4 0x24

private def encSer11SetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5302 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x831c 0x80
    relocs := [
      { offset := 0x020, kind := .adrpHi21, target := .atom cst8_off148AtomId 0, addend := 0 },
      { offset := 0x028, kind := .ldst64Lo12, target := .atom cst8_off148AtomId 0, addend := 0 },
      { offset := 0x064, kind := .adrpHi21, target := .atom cst8_off140AtomId 0, addend := 0 },
      { offset := 0x068, kind := .ldst64Lo12, target := .atom cst8_off140AtomId 0, addend := 0 },
      { offset := 0x074, kind := .adrpHi21, target := .atom cst8_off138AtomId 0, addend := 0 },
      { offset := 0x078, kind := .ldst64Lo12, target := .atom cst8_off138AtomId 0, addend := 0 }
    ] }

private theorem encSer11SetupAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encSer11SetupAtom 0x831c = true := by decide +kernel

private def ser11SetupRodata (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst8_off138Atom plSub ∗
  RODataAtomLoaded cst8_off140Atom plSub ∗
  RODataAtomLoaded cst8_off148Atom plSub

private instance instSepPersistentSer11SetupRodata (plSub : LinkPlacement) :
    AtomSep.SepPersistent (ser11SetupRodata plSub) := by
  unfold ser11SetupRodata; infer_instance

private theorem rodata_ser11_setup_sub (pl : LinkPlacement) :
    KyberEncapsRodataCtx pl ⊢
      ser11SetupRodata (shiftAtomPl pl kyberEncapsNeonAtom.id encSer11SetupAtom.id 0x831c) := by
  unfold ser11SetupRodata
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off138Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off140Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off148Atom)]
  unfold KyberEncapsRodataCtx
  sep_cancel

theorem ptsTo_quad512_eq (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512) (h3 : b3.length = 512) :
    ptsTo (spF + BitVec.ofNat 64 off) dq (b0 ++ (b1 ++ (b2 ++ b3))) =
      (ptsTo (spF + BitVec.ofNat 64 off) dq b0 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x200)) dq b1 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x400)) dq b2 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x600)) dq b3) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0, BitVec.add_assoc, ← BitVec.ofNat_add,
      ptsTo_append (by simp [h1, h2, h3]), h1, BitVec.add_assoc, ← BitVec.ofNat_add,
      ptsTo_append (by simp [h2, h3]), h2, BitVec.add_assoc, ← BitVec.ofNat_add]

section SetupStep
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx poly16Bytes

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_ser11_setup_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x2a30#64)
    (hx20 : rb.x20 = spF + 0x3260#64) (hx22 : rb.x22 = spF + 0x70e0#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rbOut : MachineRegs,
      EncSer11RowRegs spF 0 rbOut →
      Reaches onExit (plSub.atomAddr encSer11SetupAtom.id + 0x80#64)
        (CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ regsOwn rbOut ∗
          ser11ConstSpills spF ∗
          ptsTo (spF + 0x3258#64) .full (leBytes64 4#64) ∗
          ptsTo (spF + 0x3a60#64) .full (leBytes64 0#64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encSer11SetupAtom.id + 0#64)
      (CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x970#64) 16 ∗ ptsToUninit (spF + 0x980#64) 16 ∗
        ptsToUninit (spF + 0x990#64) 16 ∗ ptsToUninit (spF + 0x9a0#64) 16 ∗
        ptsToUninit (spF + 0x3258#64) 8 ∗ ptsToUninit (spF + 0x3a60#64) 8 ∗ R) post := by
  dsimp only [ser11SetupRodata]
  rw [show rb = { rb with
        sp := spF, x19 := spF + 0x2a30#64, x20 := spF + 0x3260#64,
        x22 := spF + 0x70e0#64, x29 := spF + 0x8120#64 }
      by cases rb; simp_all]
  ntt768_chunk_steps to 0x80
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hregs : EncSer11RowRegs spF 0 rbOut := by
    rw [hrbOut]; unfold EncSer11RowRegs; dsimp only
    rw [cst8_off138_word64, cst8_off140_word64, cst8_off148_word64]
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      by change (spF + 0x7000#64) + 0xae0#64 = _; rw [BitVec.add_assoc]; rfl,
      rfl,
      by change (spF + 0x7000#64) + 0xe50#64 = _; rw [BitVec.add_assoc]; rfl,
      by change (spF + 0x5000#64) + 0xa70#64 = _; rw [BitVec.add_assoc]; rfl,
      rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hc0 : Ntt768SimdBase.dup4x32
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32188#64) &&& 18446744069414649855#64 ||| 10289152#64)))) =
      dup4x32 10321340#32 := by decide +kernel
  have hc1 : Ntt768SimdBase.dup4x32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1664#64))) =
      dup4x32 1664#32 := by decide +kernel
  have hc2 : Ntt768SimdBase.dup4x32
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 576451956344616960#64)))) =
      dup4x32 0x07fff800#32 := by decide +kernel
  refine Reaches.mono_pre ?_ (hcont rbOut hregs)
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits,
    show (8#5 == 31#5) = false from rfl, show (9#5 == 31#5) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    ser11SetupRodata, ser11ConstSpills]
  rw [hc0, hc1, hc2]; sep_perm

end SetupStep

/-- Reusable `bl memcpy` stepper for `kyberEncapsNeonAtom` preserving `CalleeSavedPreserved` + `simd`. -/
theorem step_memcpy_simd_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (off endOff n : Nat)
    {spF dstPtr srcPtr : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrsp : rb.sp = spF) (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr)
    (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hn_lo : 145 ≤ n := by decide) (hn_hi : n ≤ 4096 := by decide)
    (hlen : srcBs.length = n)
    (hdst_va : dstPtr.toNat + n ≤ 2 ^ 64) (hsrc_va : srcPtr.toNat + n ≤ 2 ^ 64)
    (hend : off + 4 = endOff := by rfl)
    (hrel : AtomSep.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } :=
      by decide +kernel)
    (hmem : off ∈ KyberEncapsCtx.encapsNeonCallOffs := by decide)
    (hw0 : (Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' → rb'.x0 = dstPtr → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 endOff)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr dq srcBs ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dstPtr n ∗ ptsTo srcPtr dq srcBs ∗ R)) post := by
  subst hend
  have hn_bv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine step_call26_kyber (cap := 1136) (off := off)
    (r := { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 dq srcBs) (ctx_encNeon pl) hrel
    (hpl.veneer_encaps off hmem) rfl (kyberCtx_memcpy_uninit_simd_ok hpl dq srcBs)
    (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := hw0) (halign_atom := rfl)
    (hsp := hrsp ▸ hsp_al) (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hrsp, hx0, hx1, hx2, hn_bv, hlen]
      have hφ : 145 ≤ n ∧ n ≤ 4096 ∧ n = n ∧ dstPtr.toNat + n ≤ 2 ^ 64 ∧ srcPtr.toNat + n ≤ 2 ^ 64 :=
        ⟨hn_lo, hn_hi, rfl, hdst_va, hsrc_va⟩
      change _ ⊢ StackBelow spF 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rb' hcs => ?_)
  dsimp only [memcpyUninitSimdSpec]; rw [hrsp, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dstPtr ∧ rb'.simd = rb.simd⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
        ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr dq srcBs ∗ R))
    (by sep_cancel)
    (Reaches.pure_left fun ⟨hx0', hsimd'⟩ => hcont rb' hcs hx0' hsimd')

section InitCompose
attribute [local irreducible] Kyber1024LoadedCtx poly16Bytes

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberEncapsNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
/-- Steps `kyberEncapsNeonAtom` `+0x82f4 .. +0x839c`: copies `u0..u3` (`2048` B) from
    `spF + 0x70e0` to `spF + 0x3260` and initializes `EncSer11RowRegs spF 0` + `ser11ConstSpills`. -/
theorem step_enc_ser11_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) {spF : BitVec 64} {u0 u1 u2 u3 : Poly16}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x2a30#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ (rbOut : MachineRegs) (hdrBs : List (BitVec 8)),
      EncSer11RowRegs spF 0 rbOut →
      hdrBs.length = 8 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ser11ConstSpills spF ∗
          ptsTo (spF + 0x3258#64) .full (leBytes64 4#64) ∗
          ptsTo (spF + 0x3260#64) .full (poly16Bytes u0) ∗
          ptsTo (spF + 0x3460#64) .full (poly16Bytes u1) ∗
          ptsTo (spF + 0x3660#64) .full (poly16Bytes u2) ∗
          ptsTo (spF + 0x3860#64) .full (poly16Bytes u3) ∗
          ptsTo (spF + 0x3a60#64) .full (leBytes64 0#64) ∗
          ptsTo (spF + 0x70e0#64) .full hdrBs ∗
          ptsToUninit (spF + 0x70e8#64) 512 ∗
          ptsToUninit (spF + 0x72e8#64) 0x7f8 ∗
          ptsToUninit (spF + 0x7ae0#64) 520 ∗
          ptsToUninit (spF + 0x7ce8#64) 8 ∗
          ptsToUninit (spF + 0x7cf0#64) 352 ∗
          ptsToUninit (spF + 0x7e50#64) 352 ∗
          ptsToUninit (spF + 0x7fb0#64) 0x130 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x970#64) 64 ∗
        ptsToUninit (spF + 0x3258#64) 0x810 ∗
        ptsTo (spF + 0x70e0#64) .full (poly16Bytes u0) ∗
        ptsTo (spF + 0x72e0#64) .full (poly16Bytes u1) ∗
        ptsTo (spF + 0x74e0#64) .full (poly16Bytes u2) ∗
        ptsTo (spF + 0x76e0#64) .full (poly16Bytes u3) ∗
        ptsToUninit (spF + 0x78e0#64) 0x800 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let uAll := poly16Bytes u0 ++ (poly16Bytes u1 ++ (poly16Bytes u2 ++ poly16Bytes u3))
  have huAll_len : uAll.length = 2048 := by simp [uAll, poly16Bytes_length]
  have hu_src := (ptsTo_quad512_eq spF 0x70e0 .full
    (poly16Bytes_length u0) (poly16Bytes_length u1)
    (poly16Bytes_length u2) (poly16Bytes_length u3)).symm
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu_src
  rw [sp_uninit_split spF 0x3258 8 0x808, sp_uninit_split spF 0x3260 2048 8]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [show rb = { rb with sp := spF, x19 := spF + 0x2a30#64, x29 := spF + 0x8120#64 }
      by cases rb; simp_all]
  refine enter_enc_subAtom 5301 0x82f4 0x24 encUCopyPrepBytes ?_ (hbs := fast_slice_eq); ntt768_chunk_steps to 0x24
  refine exit_enc_subAtom 5301 0x82f4 0x24 0x8318 encUCopyPrepBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs_at fun rb0 hrb0 => ?_
  have hsp_0 : rb0.sp = spF := by subst hrb0; rfl
  have hx0_0 : rb0.x0 = spF + 0x3260#64 := by subst hrb0; rfl
  have hx1_0 : rb0.x1 = spF + 0x70e0#64 := by subst hrb0; rfl
  have hx2_0 : rb0.x2 = 0x800#64 := by subst hrb0; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x3260#64) 2048 ∗
        ptsTo (spF + 0x70e0#64) .full uAll ∗ _))
    (by rw [← hu_src]; sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x8318 0x831c 2048 rb0 hsp_al hsp_0 hx0_0 hx1_0 hx2_0
    (by decide) (by decide) huAll_len (spF_off_bnd hsp_va 0x3260 2048) (spF_off_bnd hsp_va 0x70e0 2048)
    (hw0 := fast_call26_word)
    (hcont := fun rb1 hcs1 _ _ => ?_)
  have hsp1 : rb1.sp = spF := hcs1.sp_eq.trans hsp_0
  have hx19_1 : rb1.x19 = spF + 0x2a30#64 := hcs1.x19_eq.trans (by subst hrb0; rfl)
  have hx20_1 : rb1.x20 = spF + 0x3260#64 := hcs1.x20_eq.trans (by subst hrb0; rfl)
  have hx22_1 : rb1.x22 = spF + 0x70e0#64 := hcs1.x22_eq.trans (by subst hrb0; rfl)
  have hx29_1 : rb1.x29 = spF + 0x8120#64 := hcs1.x29_eq.trans (by subst hrb0; rfl)
  have hu_dst := ptsTo_quad512_eq spF 0x3260 .full
    (poly16Bytes_length u0) (poly16Bytes_length u1)
    (poly16Bytes_length u2) (poly16Bytes_length u3)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu_dst
  have h70e0_split : ptsTo (spF + 0x70e0#64) .full uAll =
      (ptsTo (spF + 0x70e0#64) .full (uAll.take 8) ∗
       ptsTo (spF + 0x70e8#64) .full (uAll.drop 8)) := by
    have ht : (uAll.take 8).length = 8 := by rw [List.length_take, huAll_len]; rfl
    have hd : (uAll.drop 8).length = 2040 := by rw [List.length_drop, huAll_len]
    conv_lhs => rw [← List.take_append_drop 8 uAll]
    rw [ptsTo_append (by omega), ht, BitVec.add_assoc]; rfl
  rw [hu_dst, h70e0_split,
      sp_uninit_split spF 0x970 16 48, sp_uninit_split spF 0x980 16 32,
      sp_uninit_split spF 0x990 16 16]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine forget_ptsTo_at (addr := spF + 0x70e8#64) (bs := uAll.drop 8) ?_
  rw [show (uAll.drop 8).length = 2040 by rw [List.length_drop, huAll_len]]
  refine merge_uninit_sp spF 0x70e8 2040 0x800 0x78e0 0xff8 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x70e8 512 0xdf8, sp_uninit_split spF 0x72e8 0x7f8 0x600,
      sp_uninit_split spF 0x7ae0 520 0x3f8, sp_uninit_split spF 0x7ce8 8 0x3f0,
      sp_uninit_split spF 0x7cf0 352 0x290, sp_uninit_split spF 0x7e50 352 0x130]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encSer11SetupAtom.id 0x831c
  have hc := AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encSer11SetupAtom_ok))
  have hr := AtomSep.extract_pers ((ctx_rodata pl).trans (rodata_ser11_setup_sub pl))
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ Kyber1024LoadedCtx pl := by
    dsimp only [plSub]; refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_); sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x831c#64 =
      plSub.atomAddr encSer11SetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ _) (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _))
    (step_enc_ser11_setup_sub rb1 hsp_al hsp1 hx19_1 hx20_1 hx22_1 hx29_1 fun rbOut hregs => ?_)
  have hpc_out : plSub.atomAddr encSer11SetupAtom.id + 0x80#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x831c 0x80
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encSer11SetupAtom plSub) _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (ser11SetupRodata plSub) _) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (uAll.take 8) hregs (by rw [List.length_take, huAll_len]; rfl))

end InitCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a
