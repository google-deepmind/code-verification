/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts

/-!
# Shared Base Helpers & Pure `cbd2` Lane Algebra for `Decaps768` Re-encryption (`Decaps768ReencNoiseBase`)

Provides relocation-free `subAtom` lifting, `memset` / `memcpy` / `keccak2<136, 0x1f>` call
wrappers, spilled `.rodata` `cbd2` constant bundle (`sp + 0x7f0 .. 0x950`), and pure `BitVec` /
AdvSIMD lane lemmas for `mlkem768::incremental::decapsulate_compressed_key`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase

open Arm64 (
  leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE getSimdLane simdDeinterleaveReg
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails Dfrac MachineRegs CalleeSavedPreserved
  Reaches AbiCallOk StackBelow regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (
  AtomId LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded
  relocSiteAt step_atom_call26_frameX30
)
open VerifiedLibraries.MuslRust (
  memsetSpec memsetUninitSpec memsetSpec_frameX30 memsetUninitSpec_frameX30
  memcpySpec memcpyUninitSpec memcpySpec_frameX30 memcpyUninitSpec_frameX30
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack16x8
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdTbl16b)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  cbd2SwarSum cbd2CoeffFromWord readU32LE
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdTbl2_16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom decapsRodata16Ids decapsNeonCallOffs
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataCbdCtx
  decapsCtx_memset_uninit_ok decapsCtx_memset_ok
  decapsCtx_memcpy_uninit_ok decapsCtx_memcpy_ok
  decapsCtx_keccak2_136_1f_ok decapsCtx_keccak2_136_1f_single_ok
  reaches_with_subCtx
)

/-! ## 1. Sub-Atom Lifter & `memset` / `memcpy` / `keccak2<136, 0x1f>` Call Combinators -/

theorem decaps_bytes_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

theorem add_off_bv64 (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  subst h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ctx_decapsNeon (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl := by
  dsimp only [Decaps768LoadedCtx]; sep_cancel

theorem ctx_roCbd (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ Decaps768RodataCbdCtx pl := by
  dsimp only [Decaps768LoadedCtx, Decaps768RodataCtx]; sep_cancel

theorem ctx_zetas (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ RODataAtomLoaded zetasAtom pl := by
  dsimp only [Decaps768LoadedCtx, Decaps768RodataCtx]; sep_cancel

theorem with_decaps_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs = (decapsulateNeonAtom.bytes.drop start).take len := by rfl)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (hbnd_tot : start + len ≤ 56724 := by decide)
    (hrel : decapsulateNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide)
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)) ∗
        Decaps768LoadedCtx pl ∗ R)
      post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (Decaps768LoadedCtx pl ∗ R) post := by
  have hbnd' : start + len ≤ decapsulateNeonAtom.bytes.length := by
    rw [decaps_bytes_len]; exact hbnd_tot
  have hsub : Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)) :=
    (ctx_decapsNeon pl).trans
      (codeAtomLoaded_subslice_noRelocs hbs hlen4 hstart4 (by decide) hbnd' hrel)
  exact reaches_with_subCtx hsub (by
    change Reaches onExit
      ((pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + 0#64) _ _ at hstep
    simpa only [BitVec.add_zero] using hstep)

theorem step_decaps_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl)
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memset" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hdst_bnd : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0 = rb.x0 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl) memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    exact decapsCtx_memset_uninit_ok hpl
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        memsetUninitSpec.pre rb ∗ R := by
    dsimp only [memsetUninitSpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 memsetUninitSpec_frameX30 (ctx_decapsNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memsetUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = rb.x0⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ R))
    (by sep_frame) ?_
  exact Reaches.pure_left (hcont rb' hcs)

theorem step_decaps_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (oldBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memset" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hlen : oldBs.length = rb.x2.toNat)
    (hdst_bnd : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0 = rb.x0 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full oldBs ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl) (memsetSpec oldBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    exact decapsCtx_memset_ok hpl oldBs
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo rb.x0 .full oldBs ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (memsetSpec oldBs).pre rb ∗ R := by
    dsimp only [memsetSpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 (memsetSpec_frameX30 oldBs) (ctx_decapsNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memsetSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = rb.x0⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ R))
    (by sep_frame) ?_
  exact Reaches.pure_left (hcont rb' hcs)

theorem step_decaps_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memcpy" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hlen : srcBs.length = rb.x2.toNat)
    (hdst_bnd : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hsrc_bnd : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0 = rb.x0 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl) (memcpyUninitSpec dq srcBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    exact decapsCtx_memcpy_uninit_ok hpl dq srcBs
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (memcpyUninitSpec dq srcBs).pre rb ∗ R := by
    dsimp only [memcpyUninitSpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 (memcpyUninitSpec_frameX30 dq srcBs) (ctx_decapsNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = rb.x0⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ R))
    (by sep_frame) ?_
  exact Reaches.pure_left (hcont rb' hcs)

theorem step_decaps_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memcpy" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hdst_len : dstBs.length = rb.x2.toNat)
    (hsrc_len : srcBs.length = rb.x2.toNat)
    (hdst_bnd : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hsrc_bnd : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0 = rb.x0 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl) (memcpySpec dq dstBs srcBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    exact decapsCtx_memcpy_ok hpl dq dstBs srcBs
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (memcpySpec dq dstBs srcBs).pre rb ∗ R := by
    dsimp only [memcpySpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 (memcpySpec_frameX30 dq dstBs srcBs) (ctx_decapsNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memcpySpec]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = rb.x0⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ R))
    (by sep_frame) ?_
  exact Reaches.pure_left (hcont rb' hcs)

theorem step_decaps_keccak2_1f {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .atom keccak2_136_1fAtom.id 0 := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 1136 ≤ cap)
    (hx2 : rb.x2 = 128#64) (hx4 : rb.x4 = 128#64)
    (hlen_eq : msg0.length = msg1.length) (hlen_lt : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo rb.x1 .full (shake256List 128 msg0) ∗
          ptsTo rb.x3 .full (shake256List 128 msg1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128 ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl)
      (keccak2_136_1fSpec 128 dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    simpa [LinkPlacement.targetBase] using
      decapsCtx_keccak2_136_1f_ok hk 128 dqDesc dq0 dq1 p0 p1 msg0 msg1
  have hpure : (128 = 32 ∨ 128 = 128) ∧
      rb.x2 = BitVec.ofNat 64 128 ∧ rb.x4 = BitVec.ofNat 64 128 ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64 :=
    ⟨Or.inr rfl, hx2, hx4, hlen_eq, hlen_lt, hp0_bnd, hp1_bnd⟩
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128 ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (keccak2_136_1fSpec 128 dqDesc dq0 dq1 p0 p1 msg0 msg1).pre rb ∗ R := by
    dsimp only [keccak2_136_1fSpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30
    (keccak2_136_1fSpec_frameX30 128 dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (ctx_decapsNeon pl) hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp hcap hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [keccak2_136_1fSpec]
  exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

theorem step_decaps_keccak2_1f_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl)
    (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcall : off ∈ decapsNeonCallOffs := by decide)
    (hrel : relocSiteAt decapsulateNeonAtom.relocs off = some r := by decide)
    (htgt : r.target = .atom keccak2_136_1fAtom.id 0 := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 1136 ≤ cap)
    (hx2 : rb.x2 = 128#64) (hx4 : rb.x4 = 128#64)
    (hlen_lt : msg.length < 2 ^ 32)
    (hp_bnd : p.toNat + msg.length ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 nextOff)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
          ptsTo p dq msg ∗
          ptsTo rb.x1 .full (shake256List 128 msg) ∗
          ptsTo rb.x3 .full (shake256List 128 msg) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 off)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
        ptsTo p dq msg ∗
        ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128 ∗ R) post := by
  have hok : AbiCallOk onExit
      (pl.callTarget decapsulateNeonAtom.id off r.target)
      (Decaps768LoadedCtx pl)
      (keccak2_136_1fSingleSpec 128 dqDesc dq p msg) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon off hcall), htgt]
    simpa [LinkPlacement.targetBase] using
      decapsCtx_keccak2_136_1f_single_ok hk 128 dqDesc dq p msg
  have hpure : (128 = 32 ∨ 128 = 128) ∧
      rb.x2 = BitVec.ofNat 64 128 ∧ rb.x4 = BitVec.ofNat 64 128 ∧
      msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 :=
    ⟨Or.inr rfl, hx2, hx4, hlen_lt, hp_bnd⟩
  have hpre : Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
      ptsTo p dq msg ∗
      ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128 ∗ R ⊢
      Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (keccak2_136_1fSingleSpec 128 dqDesc dq p msg).pre rb ∗ R := by
    dsimp only [keccak2_136_1fSingleSpec]; sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30
    (keccak2_136_1fSingleSpec_frameX30 128 dqDesc dq p msg)
    (ctx_decapsNeon pl) hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp hcap hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [keccak2_136_1fSingleSpec]
  exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

/-! ## 2. Spilled `cbd2` `.rodata` Constant Slots (`sp + 0x7f0 .. 0x950`) & Placement Facts -/

theorem rodata16_align_bound {pl : LinkPlacement} (hpl : Decaps768Placement pl) (id : AtomId)
    (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

/-- The 22 spilled `16`-byte `.rodata` constants `cst16_off460 .. cst16_off5b0` at
`[sp + 0x7f0 .. sp + 0x950]`, written in `leBytes128` form so `Ntt768Step` steps `ldr q` in `O(1)`. -/
@[expose] def cbd2CstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0))

/-! ## 3. Pure Lane Algebra for Autovectorized `cbd2` (`ld4` + `tbl1` + SWAR + `tbl2` Transpose) -/

@[simp] theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (i : Fin 16) :
    lane8 (pack16x8 f) i = f i := by
  rcases i with ⟨i, hi⟩
  have hi16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hi16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [lane8, pack16x8]
    repeat (first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)])
    exact BitVec.extractLsb'_eq_self

theorem lane8_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) (j : Fin 16) :
     lane8 (word128OfBytesLE bs off) j = bs.getD (off + j.val) 0#8 := by
  rcases j with ⟨j, hj⟩
  have hj16 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hj16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [lane8, word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    repeat (first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)])
    rw [BitVec.extractLsb'_eq_self]
    try (apply congrArg (bs.getD · 0#8); omega)

private theorem getLsbD_foldl_or_byte :
    ∀ (n : Nat) (f : Nat → BitVec 8) (e : Fin 16) (b : Nat),
      b < 8 →
      ((List.range n).foldl
        (fun acc k => acc ||| ((f k).zeroExtend 128 <<< (k * 8))) 0#128).getLsbD (8 * e.val + b) =
        if e.val < n then (f e.val).getLsbD b else false
  | 0, _, e, b, _ => by simp
  | n + 1, f, e, b, hb => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    rw [getLsbD_foldl_or_byte n f e b hb]
    by_cases he : e.val = n
    · subst he
      have h2 : ¬(8 * e.val + b < e.val * 8) := by omega
      have h3 : 8 * e.val + b < 128 := by omega
      have h4 : 8 * e.val + b - e.val * 8 = b := by omega
      have h5 : e.val < e.val + 1 := by omega
      have h6 : b < 128 := by omega
      simp [h2, h3, h4, h5, h6]
    · by_cases hlt : e.val < n
      · have hlt' : e.val < n + 1 := by omega
        have hsmall : 8 * e.val + b < n * 8 := by omega
        simp [hlt, hlt', hsmall]
      · have hgt : ¬(e.val < n + 1) := by omega
        have hlt8 : ¬(8 * e.val + b < n * 8) := by omega
        have hlt128 : 8 * e.val + b < 128 := by omega
        have hsub128 : 8 * e.val + b - n * 8 < 128 := by omega
        have hsub_ge8 : 8 ≤ 8 * e.val + b - n * 8 := by omega
        have hfn : (f n).getLsbD (8 * e.val + b - n * 8) = false :=
          BitVec.getLsbD_of_ge _ _ hsub_ge8
        simp [hlt, hgt, hlt8, hlt128, hsub128, hfn]

theorem lane8_simdDeinterleaveReg_ld4 (bs : List (BitVec 8)) (sIdx : Nat) (hs : sIdx < 4)
    (e : Fin 16) :
    lane8 (simdDeinterleaveReg true 0#2 4 sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48)) e =
      bs.getD (4 * e.val + sIdx) 0#8 := by
  let f : Nat → BitVec 8 := fun k =>
    let idx := k * 4 + sIdx
    let chunk := match idx / 16 with
      | 0 => word128OfBytesLE bs 0
      | 1 => word128OfBytesLE bs 16
      | 2 => word128OfBytesLE bs 32
      | _ => word128OfBytesLE bs 48
    lane8 chunk ⟨idx % 16, Nat.mod_lt _ (by decide)⟩
  have hfold : simdDeinterleaveReg true 0#2 4 sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
      (List.range 16).foldl (fun acc k => acc ||| ((f k).zeroExtend 128 <<< (k * 8))) 0#128 := by
    unfold simdDeinterleaveReg
    have h8 : 8 <<< (0#2).toNat = 8 := by decide
    simp only [↓reduceIte, h8, Nat.reduceDiv]
    congr 1; funext acc k
    dsimp only [f, lane8, BitVec.zeroExtend, getSimdLane]
    congr 1; congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmask : ((1#128 <<< 8) - 1#128).getLsbD i = (BitVec.setWidth 128 0xff#8).getLsbD i :=
      rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases hi8 : i < 8
    · have hm8 : (0xff#8 : BitVec 8).getLsbD i = true := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [hi8, hm8, decide_true, Bool.and_true, Bool.true_and]
      congr 1; omega
    · have hm8 : (0xff#8 : BitVec 8).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp only [hi8, hm8, decide_false, Bool.and_false, Bool.false_and]
  rw [hfold]
  have hval : lane8 ((List.range 16).foldl
      (fun acc k => acc ||| ((f k).zeroExtend 128 <<< (k * 8))) 0#128) e = f e.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [lane8, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    rw [getLsbD_foldl_or_byte 16 f e b hb]
    simp only [e.isLt, ↓reduceIte]
  rw [hval]
  dsimp only [f]
  have hdiv : (e.val * 4 + sIdx) / 16 < 4 := by omega
  rcases hq : (e.val * 4 + sIdx) / 16 with _ | _ | _ | q
  · change lane8 (word128OfBytesLE bs 0) ⟨(e.val * 4 + sIdx) % 16, _⟩ = _
    rw [lane8_word128OfBytesLE]; dsimp only; apply congrArg (bs.getD · 0#8); omega
  · simp only [Nat.reduceAdd]; rw [lane8_word128OfBytesLE]; dsimp only; apply congrArg (bs.getD · 0#8); omega
  · simp only [Nat.reduceAdd]; rw [lane8_word128OfBytesLE]; dsimp only; apply congrArg (bs.getD · 0#8); omega
  · have hq0 : q = 0 := by omega
    subst hq0; simp only [Nat.reduceAdd]; rw [lane8_word128OfBytesLE]; dsimp only
    apply congrArg (bs.getD · 0#8); omega

private theorem bytes4_eq_lane32 (w : BitVec 128) (c : Fin 4) :
    lane8 w ⟨4 * c.val + 3, by omega⟩ ++ lane8 w ⟨4 * c.val + 2, by omega⟩ ++
      lane8 w ⟨4 * c.val + 1, by omega⟩ ++ lane8 w ⟨4 * c.val, by omega⟩ =
      lane32 w c := by
  simp only [lane8, lane32]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  congr 1; omega

private theorem zero3_append_eq_zext32 (b : BitVec 8) :
    0#8 ++ 0#8 ++ 0#8 ++ b = b.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
  · simp only [h8, ↓reduceIte, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge b i (by omega), ite_self]

theorem lane32_simdTbl16b_zext8 (tab idxVec : BitVec 128) (c : Fin 4) (k : Nat)
    (hk : k < 16 := by decide)
    (hb0 : (lane8 idxVec ⟨4 * c.val, by omega⟩).toNat = k := by decide)
    (hb1 : 16 ≤ (lane8 idxVec ⟨4 * c.val + 1, by omega⟩).toNat := by decide)
    (hb2 : 16 ≤ (lane8 idxVec ⟨4 * c.val + 2, by omega⟩).toNat := by decide)
    (hb3 : 16 ≤ (lane8 idxVec ⟨4 * c.val + 3, by omega⟩).toNat := by decide) :
    lane32 (simdTbl16b tab idxVec) c = (lane8 tab ⟨k, hk⟩).zeroExtend 32 := by
  rw [← bytes4_eq_lane32]
  have hn1 : ¬((lane8 idxVec ⟨4 * c.val + 1, by omega⟩).toNat < 16) := by omega
  have hn2 : ¬((lane8 idxVec ⟨4 * c.val + 2, by omega⟩).toNat < 16) := by omega
  have hn3 : ¬((lane8 idxVec ⟨4 * c.val + 3, by omega⟩).toNat < 16) := by omega
  simp only [simdTbl16b, lane8_pack16x8, hb0, hk, hn1, hn2, hn3, ↓reduceDIte]
  exact zero3_append_eq_zext32 _

theorem or_shl_u32_le (b0 b1 b2 b3 : BitVec 8) :
    (((b1.zeroExtend 32 <<< 8) ||| b0.zeroExtend 32) |||
      ((b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24))) =
      b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24]
  · by_cases h16 : i < 16
    · have h24 : i < 24 := by omega
      have hs8 : i - 8 < 8 := by omega
      have hs32 : i - 8 < 32 := by omega
      have hb0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h8, h16, h24, hs8, hs32, hb0]
    · by_cases h24 : i < 24
      · have hs1 : ¬(i - 8 < 8) := by omega
        have heq16 : i - 8 - 8 = i - 16 := by omega
        have hs2' : i - 16 < 8 := by omega
        have hs32a : i - 8 < 32 := by omega
        have hs32b : i - 16 < 32 := by omega
        have hb0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hb1 : b1.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24, hs1, heq16, hs2', hs32a, hs32b, hb0, hb1]
      · have hs1 : ¬(i - 8 < 8) := by omega
        have hs2 : ¬(i - 8 - 8 < 8) := by omega
        have heq24 : i - 8 - 8 - 8 = i - 24 := by omega
        have hs32a : i - 8 < 32 := by omega
        have hs32b : i - 16 < 32 := by omega
        have hs32c : i - 24 < 32 := by omega
        have hb0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hb1 : b1.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hb2 : b2.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24, hs1, hs2, heq24, hs32a, hs32b, hs32c, hb0, hb1, hb2]

theorem readU32LE_eq_getD (bs : List (BitVec 8)) (w : Nat) :
    readU32LE bs w =
      bs.getD (4 * w + 3) 0#8 ++ bs.getD (4 * w + 2) 0#8 ++
      bs.getD (4 * w + 1) 0#8 ++ bs.getD (4 * w) 0#8 := by
  have hget (k : Nat) : bs.toArray.getD k 0#8 = bs.getD k 0#8 := by
    by_cases hk : k < bs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, hk]
  simp only [readU32LE, hget]

/-- Halfword `cbd2` coefficient extraction from `(lo, hi)` of `cbd2SwarSum w`. -/
@[expose] def cbd2HalfCoeff (lo hi : BitVec 16) (c : Fin 8) : BitVec 16 :=
  if c.val < 4 then
    ((lo >>> (4 * c.val)) &&& 3#16) - ((lo >>> (4 * c.val + 2)) &&& 3#16)
  else
    let r := c.val - 4
    ((hi >>> (4 * r)) &&& 3#16) - ((hi >>> (4 * r + 2)) &&& 3#16)

theorem cbd2HalfCoeff_eq_cbd2CoeffFromWord (w : BitVec 32) (c : Fin 8) :
    cbd2HalfCoeff ((cbd2SwarSum w).setWidth 16) (((cbd2SwarSum w) >>> 16).setWidth 16) c =
      cbd2CoeffFromWord w c := by
  unfold cbd2HalfCoeff cbd2CoeffFromWord
  have htrunc_sub (x y : BitVec 32) :
      (x - y).setWidth 16 = x.setWidth 16 - y.setWidth 16 := by
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_neg_of_le (by decide), ← BitVec.sub_eq_add_neg]
  rw [BitVec.truncate_eq_setWidth, htrunc_sub]
  have hpart (d : BitVec 32) (s : Nat) (hs : s ≤ 14) :
      ((d >>> s) &&& 3#32).setWidth 16 = ((d.setWidth 16) >>> s) &&& 3#16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hb,
      decide_true, Bool.true_and]
    by_cases hb2 : b < 2
    · have hs0 : s < 16 := by omega
      have hs1 : s + 1 < 16 := by omega
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [hs0, hs1]
    · rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
          b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
  have hpart_hi (d : BitVec 32) (s : Nat) (hs : s ≤ 14) :
      ((d >>> (16 + s)) &&& 3#32).setWidth 16 = (((d >>> 16).setWidth 16) >>> s) &&& 3#16 := by
    rw [BitVec.shiftRight_add]
    exact hpart (d >>> 16) s hs
  by_cases hc : c.val < 4
  · simp only [hc, ↓reduceIte]
    rw [hpart _ _ (by omega), hpart _ _ (by omega)]
  · simp only [hc, ↓reduceIte]
    have h1 : 4 * c.val = 16 + 4 * (c.val - 4) := by omega
    have h2 : 16 + 4 * (c.val - 4) + 2 = 16 + (4 * (c.val - 4) + 2) := by omega
    rw [h1, h2, hpart_hi _ _ (by omega), hpart_hi _ _ (by omega)]

private theorem ushr_mask3_eq (x m : BitVec 16) (s : Nat) (hs : 2 ≤ s)
    (h0 : m.getLsbD 0 = true := by decide) (h1 : m.getLsbD 1 = true := by decide)
    (hi_false : ∀ i : Fin 16, 2 ≤ i.val → i.val + s < 16 → m.getLsbD i.val = false := by decide) :
    (x >>> s) &&& m = (x >>> s) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h2 : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [h0, h1]
  · by_cases hlt : i + s < 16
    · have hm1 : m.getLsbD i = false := hi_false ⟨i, hi⟩ (by dsimp only; omega) hlt
      have hm2 : (3#16 : BitVec 16).getLsbD i = false := by
        rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
            i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [hm1, hm2]
    · simp [BitVec.getLsbD_of_ge x (s + i) (by omega)]

@[simp] theorem ushr8_bic_0xfc_eq (x : BitVec 16) : (x >>> 8) &&& 0xff03#16 = (x >>> 8) &&& 3#16 :=
  ushr_mask3_eq x 0xff03#16 8 (by decide)

@[simp] theorem ushr10_bic_0x3c_eq (x : BitVec 16) : (x >>> 10) &&& 0xffc3#16 = (x >>> 10) &&& 3#16 :=
  ushr_mask3_eq x 0xffc3#16 10 (by decide)

@[simp] theorem ushr12_bic_0x0c_eq (x : BitVec 16) : (x >>> 12) &&& 0xfff3#16 = (x >>> 12) &&& 3#16 :=
  ushr_mask3_eq x 0xfff3#16 12 (by decide)

theorem ushr14_eq_and3 (x : BitVec 16) :
    x >>> 14 = (x >>> 14) &&& 3#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h2 : i < 2
  · have hm : (3#16 : BitVec 16).getLsbD i = true := by revert i; decide
    simp [hm]
  · have hsh' : x.getLsbD (14 + i) = false := BitVec.getLsbD_of_ge x (14 + i) (by omega)
    simp [hsh']

private theorem byte_pair_eq_lane16 (v : BitVec 128) (k : Fin 8) :
    lane8 v ⟨2 * k.val + 1, by omega⟩ ++ lane8 v ⟨2 * k.val, by omega⟩ = lane16 v k := by
  simp only [lane8, lane16]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  congr 1; omega

private theorem pack16x8_pair_lane16 (f : Fin 16 → BitVec 8) (i : Fin 8) :
    lane16 (pack16x8 f) i =
      f ⟨2 * i.val + 1, by omega⟩ ++ f ⟨2 * i.val, by omega⟩ := by
  rw [← byte_pair_eq_lane16, lane8_pack16x8, lane8_pack16x8]

theorem lane16_simdTbl2_lo (v0 v1 idxVec : BitVec 128) (i k : Fin 8)
    (he0 : (lane8 idxVec ⟨2 * i.val, by omega⟩).toNat = 2 * k.val := by decide)
    (he1 : (lane8 idxVec ⟨2 * i.val + 1, by omega⟩).toNat = 2 * k.val + 1 := by decide) :
    lane16 (simdTbl2_16b v0 v1 idxVec) i = lane16 v0 k := by
  unfold simdTbl2_16b
  rw [pack16x8_pair_lane16]
  have hk0 : 2 * k.val < 16 := by omega
  have hk1 : 2 * k.val + 1 < 16 := by omega
  simp only [he0, he1, hk0, hk1, ↓reduceDIte]
  exact byte_pair_eq_lane16 v0 k

theorem lane16_simdTbl2_hi (v0 v1 idxVec : BitVec 128) (i k : Fin 8)
    (he0 : (lane8 idxVec ⟨2 * i.val, by omega⟩).toNat = 16 + 2 * k.val := by decide)
    (he1 : (lane8 idxVec ⟨2 * i.val + 1, by omega⟩).toNat = 16 + 2 * k.val + 1 := by decide) :
    lane16 (simdTbl2_16b v0 v1 idxVec) i = lane16 v1 k := by
  unfold simdTbl2_16b
  rw [pack16x8_pair_lane16]
  have hn0 : ¬(16 + 2 * k.val < 16) := by omega
  have hn1 : ¬(16 + 2 * k.val + 1 < 16) := by omega
  have hk0 : 16 + 2 * k.val < 32 := by omega
  have hk1 : 16 + 2 * k.val + 1 < 32 := by omega
  have hs0 : 16 + 2 * k.val - 16 = 2 * k.val := by omega
  have hs1 : 16 + 2 * k.val + 1 - 16 = 2 * k.val + 1 := by omega
  simp only [he0, he1, hn0, hn1, hk0, hk1, ↓reduceDIte, hs0, hs1]
  exact byte_pair_eq_lane16 v1 k

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
