/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac

/-!
# `ByteEncode_12` Serialization of `tHat` and `sHat` (`KyberKeyGenEncode`)

Proves `+0x6e3c .. +0x7178` of `kyberKeyGenNeonAtom`: unswaps `rho` halves into
`[sp+0x51d0..sp+0x51f0)` and runs the two rolled `4 × 16` NEON `ByteEncode_12` loops producing
`pk = ByteEncode_12(tHat) ‖ rho` at `sp+0x5250` and `skPke = ByteEncode_12(sHat)` at `sp+0x5bd0`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode

open Arm64 (leBytes16 leBytes32 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open CryptoGames.MLKEM (mlkemQ Poly Poly16 zeroPoly byteEncode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (SubLink poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (ser12PairBytes merge_ptsTo24_ser12)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (dstUninit24 step_ser12_16_iters)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq bytes32_exists_pair reaches_bupd_at reaches_forget_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans (
  ptsToUninit_384_eq_slots24 slots24_zero_eq_ptsTo_384
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  kgHeaderSep polyVec4Sep polyVec4Sep_to_uninit Vec4Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase (
  kg_drop_take_of_region kg_call_bl_of_region kg_sp_off_len_bound
  reaches_with_kg_code reaches_drop_kg_code reaches_enter_kg_subAtom reaches_exit_kg_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackDEncodeSpec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Sub-Atom Slices & Basic Combinators -/

local macro "def_enc_sub " nm:ident idx:num off:num len:num : command =>
  `(private def $nm : CodeAtom := subAtom $idx
      (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom $off $len))

def_enc_sub kgPre1SubAtom 4600 0x6e3c 0x24
def_enc_sub kgInit1SubAtom 4601 0x6e64 0x30
def_enc_sub kgZeroSubAtom 4602 0x6e94 0x6c
def_enc_sub kgSer1SubAtom 4603 0x6f00 0x98
def_enc_sub kgMid1aSubAtom 4604 0x6f98 0x18
def_enc_sub kgMid1bSubAtom 4605 0x6fb4 0x10
def_enc_sub kgTail1SubAtom 4606 0x6fc8 0x14
def_enc_sub kgPre2SubAtom 4607 0x6fdc 0x28
def_enc_sub kgInit2SubAtom 4608 0x7008 0x28
def_enc_sub kgSer2SubAtom 4609 0x709c 0x98
def_enc_sub kgMid2aSubAtom 4610 0x7134 0x18
def_enc_sub kgMid2bSubAtom 4611 0x7150 0x10
def_enc_sub kgTail2SubAtom 4612 0x7164 0x14

private def kgEncodeWindowBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6e3c 0x33c

private theorem kgEncodeWindowBytes_eq :
    kgEncodeWindowBytes = (kyberKeyGenNeonAtom.bytes.drop 0x6e3c).take 0x33c := by decide +kernel

private theorem kg_slice_eq {bs : List (BitVec 8)} {off rel len : Nat}
    (hoff : off = 0x6e3c + rel := by decide) (hrel : rel + len ≤ 0x33c := by decide)
    (h : bs = (kgEncodeWindowBytes.drop rel).take len := by decide +kernel) :
    bs = (kyberKeyGenNeonAtom.bytes.drop off).take len := by
  rw [hoff, kg_drop_take_of_region kgEncodeWindowBytes_eq hrel]; exact h

private theorem kg_bl_word_eq {off rel : Nat}
    (hoff : off = 0x6e3c + rel := by decide) (hrel : rel + 4 ≤ 0x33c := by decide)
    (h : word32OfBytesLE kgEncodeWindowBytes rel &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
  kg_call_bl_of_region kgEncodeWindowBytes_eq (by omega) (by omega)
    (by rw [show off - 0x6e3c = rel by omega]; exact h)

private theorem byteEncode12_len (f : Poly) : (byteEncode 12 f).length = 0x180 := byteEncode_length 12 f
private theorem replicate_0x600_len : (List.replicate 0x600 (0#8 : BitVec 8)).length = 0x600 := List.length_replicate

private theorem subLink_pc_sub {atom : CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} {delta target : BitVec 64} (sub : CodeAtom)
    (h : SubLink atom pl brOff pl')
    (heq : BitVec.ofNat 64 brOff - delta = target := by decide +kernel) :
    pl'.atomAddr sub.id - delta = pl.atomAddr atom.id + target := by
  rw [BitVec.sub_eq_add_neg]; exact h.pc_step sub (by rw [← BitVec.sub_eq_add_neg]; exact heq)

private def KgKeep (sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x29 = sp + 0x63a0#64 ∧
  rb.x19 = x19v ∧ rb.x20 = x20v ∧ rb.x21 = x21v ∧ rb.x22 = x22v ∧
  rb.x23 = x23v ∧ rb.x24 = x24v ∧ rb.x25 = x25v ∧ rb.x26 = x26v

private theorem kgKeep_of_cs {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64}
    {rb rb' : MachineRegs} (hk : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hcs : CalleeSavedPreserved rb rb') :
    KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' :=
  ⟨hcs.sp_eq.trans hk.1, hcs.x29_eq.trans hk.2.1, hcs.x19_eq.trans hk.2.2.1,
   hcs.x20_eq.trans hk.2.2.2.1, hcs.x21_eq.trans hk.2.2.2.2.1,
   hcs.x22_eq.trans hk.2.2.2.2.2.1, hcs.x23_eq.trans hk.2.2.2.2.2.2.1,
   hcs.x24_eq.trans hk.2.2.2.2.2.2.2.1, hcs.x25_eq.trans hk.2.2.2.2.2.2.2.2.1,
   hcs.x26_eq.trans hk.2.2.2.2.2.2.2.2.2⟩

private theorem step_kg_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst : BitVec 64} {len off : Nat}
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none) (hsp16 : sp.toNat % 16 = 0)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1.truncate 8 = 0#8) (hx2 : rb.x2.toNat = len)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post :=
  KyberKeyGenCallBase.step_kg_memset_uninit hpl hven hkeep.1 hsp16 hx0 hx1 hx2 hdst_bnd hw hrel
    (fun rb' hcs => hcont rb' (kgKeep_of_cs hkeep hcs)) hperm

private theorem step_kg_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst src : BitVec 64} {len off : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none) (hsp16 : sp.toNat % 16 = 0)
    (hlen : srcBs.length = len) (hdst_bnd : dst.toNat + len ≤ 2 ^ 64) (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post :=
  KyberKeyGenCallBase.step_kg_memcpy_uninit hpl dq srcBs hven hkeep.1 hsp16 hx0 hx1 hx2
    hlen hdst_bnd hsrc_bnd hw hrel (fun rb' hcs => hcont rb' (kgKeep_of_cs hkeep hcs)) hperm

/-! ## 2. Shared 384-Byte Zero-Init & Unified 16-Iter `serialize_12` Inner Loop -/

private theorem truncate16_zext128 (x : BitVec 16) : (x.zeroExtend 128).truncate 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

private theorem readReg64_gpr8 (r : MachineRegs) : r.readReg64 (.gpr 8#5) = r.x8 := rfl
private theorem readReg64_gpr20 (r : MachineRegs) : r.readReg64 (.gpr 20#5) = r.x20 := rfl

private theorem bv_mul32_succ (c : Nat) : BitVec.ofNat 64 (32 * c) + 0x20#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]

private theorem bv_mul24_succ (c : Nat) : BitVec.ofNat 64 (24 * c) + 0x18#64 = BitVec.ofNat 64 (24 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 24 * c + 24 = 24 * (c + 1) by omega]

private theorem srcCur_0x10_advance (src srcCur : BitVec 64) (c : Nat)
    (hsrc : srcCur = src + BitVec.ofNat 64 (32 * c)) :
    (srcCur + 0x10#64) + 0x20#64 = src + BitVec.ofNat 64 (32 * (c + 1)) + 0x10#64 := by
  rw [hsrc, BitVec.add_assoc (src + _), show (0x10#64 : BitVec 64) + 0x20#64 = 0x20#64 + 0x10#64 from rfl,
      ← BitVec.add_assoc (src + _), BitVec.add_assoc src, bv_mul32_succ]

private theorem finish_ser12_iter {onExit : ProcessOutcome → Prop}
    {pc srcCur dstCur : BitVec 64} {dq : Dfrac} {sub : CodeAtom} {pl' : LinkPlacement}
    {r : MachineRegs} {w0 w6 w12 w18 : BitVec 32} {h4 h10 h16 h22 : BitVec 16}
    {v0 v1 : BitVec 128} {P R' : SepProp} {post : BitVec 64 → SepProp}
    (hbs : leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
        leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22 = ser12PairBytes v0 v1)
    (hcont : Reaches onExit pc
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗ ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
       ptsTo dstCur .full (ser12PairBytes v0 v1) ∗ R') post)
    (hperm : P ⊢
      (ptsTo dstCur .full (leBytes32 w0) ∗ ptsTo (dstCur + 4#64) .full (leBytes16 h4) ∗
       ptsTo (dstCur + 6#64) .full (leBytes32 w6) ∗ ptsTo (dstCur + 10#64) .full (leBytes16 h10) ∗
       ptsTo (dstCur + 12#64) .full (leBytes32 w12) ∗ ptsTo (dstCur + 16#64) .full (leBytes16 h16) ∗
       ptsTo (dstCur + 18#64) .full (leBytes32 w18) ∗ ptsTo (dstCur + 22#64) .full (leBytes16 h22)) ∗
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗ ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗ R') := by sep_frame) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [merge_ptsTo24_ser12 dstCur, hbs]
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem bne_0x180_of_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (24 * c) + 0x18#64 == 0x180#64) = false := by
  rw [bv_mul24_succ, beq_eq_false_iff_ne]
  intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have h1 : (24 * (c + 1)) % 2 ^ 64 = 24 * (c + 1) := Nat.mod_eq_of_lt (by omega)
  rw [h1] at this; omega

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 List.replicate

set_option maxHeartbeats 400000 in
private theorem step_kg_zero384 {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      rb'.x8 = 0#64 → rb'.x9 = x21v → rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr kgZeroSubAtom.id + 0x6c#64)
        (CodeAtomLoaded kgZeroSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (sp + 0x950#64) .full (List.replicate 384 0#8) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgZeroSubAtom.id + 0#64)
      (CodeAtomLoaded kgZeroSubAtom pl' ∗ regsOwn rb0 ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗ R) post := by
  rw [ptsToUninit_384_eq_slots24 (sp + 0x950#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rcases hkeep with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rb0; rename_i simd0; cases simd0
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 hv5 ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 h23 h24 h25 h26 hv5
  kp_sub_steps to 0x6c
  refine FromSeedSubBase.bind_regs fun rb' hrb' => ?_
  refine Reaches.mono_pre ?_
    (hcont rb' (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [← slots24_zero_eq_ptsTo_384 (sp + 0x950#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
/-- Unified 16-iter `serialize_12` inner loop for both `tHat` (`isLoop2 = false`, dest in `x23`)
and `sHat` (`isLoop2 = true`, dest in `x22`). -/
private theorem step_kgSer_loop {onExit : ProcessOutcome → Prop}
    (isLoop2 : Bool) {pl' : LinkPlacement}
    {sp src dst x19v x20v x21v xAux x24v x25v x26v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp x19v x20v x21v (if isLoop2 then dst else xAux)
      (if isLoop2 then xAux else dst) x24v x25v x26v rb0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = src + 0x10#64) (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp x19v x20v x21v (if isLoop2 then dst else xAux)
        (if isLoop2 then xAux else dst) x24v x25v x26v rb' →
      Reaches onExit (pl'.atomAddr (if isLoop2 then kgSer2SubAtom else kgSer1SubAtom).id + 0x98#64)
        (CodeAtomLoaded (if isLoop2 then kgSer2SubAtom else kgSer1SubAtom) pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗ ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr (if isLoop2 then kgSer2SubAtom else kgSer1SubAtom).id + 0#64)
      (CodeAtomLoaded (if isLoop2 then kgSer2SubAtom else kgSer1SubAtom) pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗ ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  rcases isLoop2 with rfl | rfl <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hkeep hcont ⊢
    refine step_ser12_16_iters (stopOff := 0x98#64)
      (fun c rb => KgKeep sp x19v x20v x21v _ _ x24v x25v x26v rb ∧
        rb.x8 = BitVec.ofNat 64 (24 * c) ∧ rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
        rb.simd.v5 = dup8x16 0x0d01#16)
      (KgKeep sp x19v x20v x21v _ _ x24v x25v x26v) hb hB hr hcanon ?_
      ⟨hkeep, hx8, by simpa using hx9, hv5⟩ hcont
    intro c hc srcCur dstCur hsrc hdst v0 v1 rb R'
      ⟨⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩, hx8c, hx9c, hv5c⟩ ⟨hnext, hexit⟩
    rw [← hsrc] at hx9c
    have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
    dsimp only [dstUninit24]; cases rb; rename_i simd; cases simd
    dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c ⊢
    cases hsp.symm; subst hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c
    ntt768_step; ntt768_step; rw [hptr_out]
    ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c; detach_let_vals
    ntt768_chunk_steps (chunk := 16, latch := true) to 0x94; detach_let_vals
    by_cases hc15 : c < 15
    · sym_branch hbr
      · refine finish_ser12_iter (srcCur := srcCur) (dstCur := dstCur) (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
        · subst_detached_lets; simp only [truncate16_zext128]; rfl
        · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            bv_mul24_succ c, srcCur_0x10_advance src srcCur c hsrc, rfl⟩
      · exfalso; simp only [readReg64_gpr8, bv64_add_eq] at hbr
        have hne := bne_0x180_of_lt15 hc15; simp [bne] at hbr; rw [hbr] at hne; cases hne
    · have hc_eq : c = 15 := by omega
      subst hc_eq; sym_branch hbr
      · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
      · refine finish_ser12_iter (srcCur := srcCur) (dstCur := dstCur) (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
        · subst_detached_lets; simp only [truncate16_zext128]; rfl
        · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-! ## 3. Rolled 4-Iteration Outer Loops (`tHat` at `+0x6e94..+0x6fdc`, `sHat` at `+0x7030..+0x7178`) -/

private theorem kg_sp_add2_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (base off len : Nat) (h : base + off + len ≤ 0x6400 ∧ 0 < len) :
    (sp + BitVec.ofNat 64 base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kg_sp_off_len_bound hbnd (base + off) len h

private theorem bv_mul_0x180 (i : Nat) : BitVec.ofNat 64 i * 0x180#64 = BitVec.ofNat 64 (384 * i) := by
  rw [show (0x180#64 : BitVec 64) = BitVec.ofNat 64 384 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem bv_mul512_succ (i : Nat) : BitVec.ofNat 64 (0x200 * i) + 0x200#64 = BitVec.ofNat 64 (0x200 * (i + 1)) := by
  rw [← BitVec.ofNat_add, show 0x200 * i + 0x200 = 0x200 * (i + 1) by omega]

private theorem bv_succ_64 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [← BitVec.ofNat_add]

private theorem x22_loop1_advance (i : Nat) :
    (0x2000#64 + BitVec.ofNat 64 (0x200 * i)) + 0x200#64 = 0x2000#64 + BitVec.ofNat 64 (0x200 * (i + 1)) := by
  rw [BitVec.add_assoc, bv_mul512_succ]

private theorem with_kg_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb : MachineRegs, rb = r → Reaches onExit pc (A ∗ regsOwn rb ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post := h r rfl

private theorem range4_map_flatten (f : Nat → List (BitVec 8)) :
    ((List.range 4).map f).flatten = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide]; simp

private theorem merge_4x384 (base : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8))
    (h0 : b0.length = 384) (h1 : b1.length = 384) (h2 : b2.length = 384) (h3 : b3.length = 384) :
    (ptsTo base .full b0 ∗ ptsTo (base + 0x180#64) .full b1 ∗
     ptsTo (base + 0x300#64) .full b2 ∗ ptsTo (base + 0x480#64) .full b3) =
    ptsTo base .full (b0 ++ (b1 ++ (b2 ++ b3))) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0, ptsTo_append (by simp [h1, h2, h3]), h1,
      ptsTo_append (by simp [h2, h3]), h2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_4x384 (base : BitVec 64) :
    ptsToUninit base 0x600 =
      (ptsToUninit base 0x180 ∗ ptsToUninit (base + 0x180#64) 0x180 ∗
       ptsToUninit (base + 0x300#64) 0x180 ∗ ptsToUninit (base + 0x480#64) 0x180) := by
  rw [show (0x600 : Nat) = 0x180 + (0x180 + (0x180 + 0x180)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
/-- Single iteration `i : Fin 4` of outer loop 1 (`tHat[i]`, `+0x6e94 → +0x6e94` / `+0x6fdc`). -/
private theorem step_kg_outer1_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x26v : BitVec 64} {cap : Nat}
    (i : Fin 4) {p16 : Poly16} {f : Poly} {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hb : PolyBounded16 1664 p16) (hr : PolyRepresents p16 f) (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * i.val)) (sp + 0x950#64) 0x180#64 0x2800#64 x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 (i.val + 1))
        (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)) + 0x10#64)
        (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
        (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rb' →
      rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + (if i.val < 3 then 0x6e94#64 else 0x6fdc#64))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
         ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) .full (byteEncode 12 f) ∗
         ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e94#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
       ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 p16)) ∗
       ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post := by
  refine reaches_enter_kg_subAtom (start := 0x6e94) (len := 0x6c) kgZeroSubAtom rfl (kg_slice_eq (rel := 0x058)) fun plZ hlinkZ => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_kg_zero384 (pl' := plZ) hsp16 hkeep hv5 fun rbZ hkZ hx8Z hx9Z hv5Z => ?_)
  refine reaches_exit_kg_subAtom kgZeroSubAtom rfl hlinkZ (endOff := 0x6f00) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6f00) (len := 0x98) kgSer1SubAtom rfl (kg_slice_eq (rel := 0x0c4)) fun plS hlinkS => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kgSer_loop false (pl' := plS) (src := sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val))
      (dst := sp + 0x950#64) hb (by decide) hr hcanon hkZ hx8Z hx9Z hv5Z fun rbS hkS => ?_)
  refine reaches_exit_kg_subAtom kgSer1SubAtom rfl hlinkS (endOff := 0x6f98) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6f98) (len := 0x18) kgMid1aSubAtom rfl (kg_slice_eq (rel := 0x15c)) fun plM1a hlinkM1a => ?_)
  rcases hkS with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbS; rename_i simdS; cases simdS; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x18; refine with_kg_regs fun rbM1a hrbM1a => ?_
  refine reaches_exit_kg_subAtom kgMid1aSubAtom rfl hlinkM1a (endOff := 0x6fb0) ?_
  have hkM1a : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rbM1a := by
    subst hrbM1a; exact ⟨rfl, rfl, rfl, rfl, rfl, x22_loop1_advance i.val, rfl, rfl, rfl, bv_succ_64 i.val⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memcpy_uninit hpl .full (byteEncode 12 f) (dst := sp + 0x5bd0#64) (src := sp + 0x950#64) (len := 384)
      (hpl.veneerAt_none (off := 0x6fb0)) hsp16 (byteEncode12_len f)
      (kg_sp_off_len_bound hsp_bnd 0x5bd0 384) (kg_sp_off_len_bound hsp_bnd 0x950 384) hkM1a
      (by subst hrbM1a; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbM1a; rfl) (by subst hrbM1a; rfl) (hw := kg_bl_word_eq (rel := 0x174))
      (hcont := fun rbC1 hkC1 => ?_))
  refine reaches_enter_kg_subAtom (start := 0x6fb4) (len := 0x10) kgMid1bSubAtom rfl (kg_slice_eq (rel := 0x178)) fun plM1b hlinkM1b => ?_
  rcases hkC1 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC1; rename_i simdC1; cases simdC1; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x10; refine with_kg_regs fun rbM1b hrbM1b => ?_
  refine reaches_exit_kg_subAtom kgMid1bSubAtom rfl hlinkM1b (endOff := 0x6fc4) ?_
  have hkM1b : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rbM1b := by
    subst hrbM1b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
      (dst := sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) (src := sp + 0x5bd0#64) (len := 384)
      (hpl.veneerAt_none (off := 0x6fc4)) hsp16 (byteEncode12_len f)
      (kg_sp_add2_bound hsp_bnd 0x5250 (384 * i.val) 384 (by omega)) (kg_sp_off_len_bound hsp_bnd 0x5bd0 384)
      hkM1b (by subst hrbM1b; simp only [bv_mul_0x180])
      (by subst hrbM1b; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbM1b; rfl) (hw := kg_bl_word_eq (rel := 0x188)) (hcont := fun rbC2 hkC2 => ?_))
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x950#64) ?_
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x5bd0#64) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6fc8) (len := 0x14) kgTail1SubAtom rfl (kg_slice_eq (rel := 0x18c)) fun plT hlinkT => ?_)
  rcases hkC2 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC2; rename_i simdC2; cases simdC2; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x10; rcases i with ⟨iv, hiv⟩
  rcases (by omega : (iv = 0 ∨ iv = 1 ∨ iv = 2) ∨ iv = 3) with hlt | rfl
  · rcases hlt with rfl | rfl | rfl <;> (
      sym_branch hbr
      rw [subLink_pc_sub kgTail1SubAtom hlinkT (target := 0x6e94#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => Reaches.mono_pre (by sep_frame)
        (hcont rbT (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide)))
  · sym_branch hbr
    rw [SubLink.pc_step kgTail1SubAtom hlinkT (target := 0x6fdc#64) (by decide +kernel)]
    refine with_kg_regs fun rbT hrbT => Reaches.mono_pre (by sep_frame)
      (hcont rbT (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrbT; dsimp only; decide))

set_option maxHeartbeats 400000 in
/-- Single iteration `i : Fin 4` of outer loop 2 (`sHat[i]`, `+0x7030 → +0x7030` / `+0x7178`). -/
private theorem step_kg_outer2_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x25v x26v : BitVec 64} {cap : Nat}
    (i : Fin 4) {p16 : Poly16} {f : Poly} {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hb : PolyBounded16 1664 p16) (hr : PolyRepresents p16 f) (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * i.val))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) x25v x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
        (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)) + 0x10#64)
        (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 (i.val + 1)) (BitVec.ofNat 64 (i.val + 1)) x26v rb' →
      rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + (if i.val < 3 then 0x7030#64 else 0x7178#64))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
         ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) .full (byteEncode 12 f) ∗
         ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7030#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
       ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 p16)) ∗
       ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
       ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post := by
  refine reaches_enter_kg_subAtom (start := 0x7030) (len := 0x6c) kgZeroSubAtom rfl (kg_slice_eq (rel := 0x1f4)) fun plZ hlinkZ => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_kg_zero384 (pl' := plZ) hsp16 hkeep hv5 fun rbZ hkZ hx8Z hx9Z hv5Z => ?_)
  refine reaches_exit_kg_subAtom kgZeroSubAtom rfl hlinkZ (endOff := 0x709c) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x709c) (len := 0x98) kgSer2SubAtom rfl (kg_slice_eq (rel := 0x260)) fun plS hlinkS => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kgSer_loop true (pl' := plS) (src := sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val))
      (dst := sp + 0x950#64) hb (by decide) hr hcanon hkZ hx8Z hx9Z hv5Z fun rbS hkS => ?_)
  refine reaches_exit_kg_subAtom kgSer2SubAtom rfl hlinkS (endOff := 0x7134) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x7134) (len := 0x18) kgMid2aSubAtom rfl (kg_slice_eq (rel := 0x2f8)) fun plM2a hlinkM2a => ?_)
  rcases hkS with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbS; rename_i simdS; cases simdS; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm; subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x18; refine with_kg_regs fun rbM2a hrbM2a => ?_
  refine reaches_exit_kg_subAtom kgMid2aSubAtom rfl hlinkM2a (endOff := 0x714c) ?_
  have hkM2a : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) x26v rbM2a := by
    subst hrbM2a; exact ⟨rfl, rfl, rfl, bv_mul512_succ i.val, rfl, rfl, rfl, rfl, bv_succ_64 i.val, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memcpy_uninit hpl .full (byteEncode 12 f) (dst := sp + 0x61d0#64) (src := sp + 0x950#64) (len := 384)
      (hpl.veneerAt_none (off := 0x714c)) hsp16 (byteEncode12_len f)
      (kg_sp_off_len_bound hsp_bnd 0x61d0 384) (kg_sp_off_len_bound hsp_bnd 0x950 384) hkM2a
      (by subst hrbM2a; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbM2a; rfl) (by subst hrbM2a; rfl) (hw := kg_bl_word_eq (rel := 0x310))
      (hcont := fun rbC1 hkC1 => ?_))
  refine reaches_enter_kg_subAtom (start := 0x7150) (len := 0x10) kgMid2bSubAtom rfl (kg_slice_eq (rel := 0x314)) fun plM2b hlinkM2b => ?_
  rcases hkC1 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC1; rename_i simdC1; cases simdC1; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm; subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x10; refine with_kg_regs fun rbM2b hrbM2b => ?_
  refine reaches_exit_kg_subAtom kgMid2bSubAtom rfl hlinkM2b (endOff := 0x7160) ?_
  have hkM2b : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) x26v rbM2b := by
    subst hrbM2b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
      (dst := sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) (src := sp + 0x61d0#64) (len := 384)
      (hpl.veneerAt_none (off := 0x7160)) hsp16 (byteEncode12_len f)
      (kg_sp_add2_bound hsp_bnd 0x5bd0 (384 * i.val) 384 (by omega)) (kg_sp_off_len_bound hsp_bnd 0x61d0 384)
      hkM2b (by subst hrbM2b; simp only [bv_mul_0x180])
      (by subst hrbM2b; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbM2b; rfl) (hw := kg_bl_word_eq (rel := 0x324)) (hcont := fun rbC2 hkC2 => ?_))
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x950#64) ?_
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x61d0#64) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x7164) (len := 0x14) kgTail2SubAtom rfl (kg_slice_eq (rel := 0x328)) fun plT hlinkT => ?_)
  rcases hkC2 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC2; rename_i simdC2; cases simdC2; dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm; subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x10; rcases i with ⟨iv, hiv⟩
  rcases (by omega : (iv = 0 ∨ iv = 1 ∨ iv = 2) ∨ iv = 3) with hlt | rfl
  · rcases hlt with rfl | rfl | rfl <;> (
      sym_branch hbr
      · rw [subLink_pc_sub kgTail2SubAtom hlinkT (target := 0x7030#64) (by decide +kernel)]
        refine with_kg_regs fun rbT hrbT => Reaches.mono_pre (by sep_frame)
          (hcont rbT (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
            (by subst hrbT; dsimp only; decide))
      · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide))
  · sym_branch hbr
    · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide)
    · rw [SubLink.pc_step kgTail2SubAtom hlinkT (target := 0x7178#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => Reaches.mono_pre (by sep_frame)
        (hcont rbT (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide))

/-! ## 4. Unified 4-Iteration Loop Driver & End-to-End `kg_trackD_encode_core` (`+0x6e3c .. +0x7178`) -/

private theorem step_kg_loop4_all {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp srcOff dstOff stgOff loopOff exitOff : BitVec 64} {cap : Nat}
    {vec16 : Fin 4 → Poly16} {vec : Array Poly}
    {Inv : Nat → MachineRegs → Prop} {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hInv0 : Inv 0 rb0)
    (hStep : ∀ (i : Fin 4) (rb : MachineRegs) (R' : SepProp), Inv i.val rb →
      (∀ rb' : MachineRegs, Inv (i.val + 1) rb' →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + (if i.val < 3 then loopOff else exitOff))
          (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
           ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
           ptsTo (sp + srcOff + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 (vec16 i))) ∗
           ptsTo (sp + dstOff + BitVec.ofNat 64 (384 * i.val)) .full (byteEncode 12 (vec.getD i.val zeroPoly)) ∗
           ptsToUninit (sp + stgOff) 0x180 ∗ R') post) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + loopOff)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
         ptsTo (sp + srcOff + BitVec.ofNat 64 (0x200 * i.val)) .full (poly32Bytes (PolyVec128 (vec16 i))) ∗
         ptsToUninit (sp + dstOff + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
         ptsToUninit (sp + stgOff) 0x180 ∗ R') post)
    (hcont : ∀ rb' : MachineRegs, Inv 4 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + exitOff)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
         polyVec4Sep (sp + srcOff) .full vec16 ∗
         ptsTo (sp + dstOff) .full (((List.range 4).map fun i => byteEncode 12 (vec.getD i zeroPoly)).flatten) ∗
         ptsToUninit (sp + stgOff) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + loopOff)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗ ptsToUninit (sp + 0x950#64) 0x180 ∗
       polyVec4Sep (sp + srcOff) .full vec16 ∗ ptsToUninit (sp + dstOff) 0x600 ∗
       ptsToUninit (sp + stgOff) 0x180 ∗ R) post := by
  unfold polyVec4Sep; rw [split_uninit_4x384 (sp + dstOff)]; simp only [BitVec.add_assoc]
  refine Reaches.mono_pre (by simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (hStep 0 rb0 _ hInv0 fun rb1 h1 => ?_)
  dsimp only [Fin.val_zero, show (0 : Nat) < 3 by decide, ↓reduceIte]
  refine Reaches.mono_pre (by simp only [Fin.val_one, Nat.mul_one, BitVec.add_assoc]; sep_cancel; exact Entails.refl _)
    (hStep 1 rb1 _ h1 fun rb2 h2 => ?_)
  dsimp only [Fin.val_one, show (1 : Nat) < 3 by decide, ↓reduceIte]
  refine Reaches.mono_pre (by simp only [Fin.val_two, Nat.reduceMul, BitVec.add_assoc]; sep_cancel; exact Entails.refl _)
    (hStep 2 rb2 _ h2 fun rb3 h3 => ?_)
  dsimp only [Fin.val_two, show (2 : Nat) < 3 by decide, ↓reduceIte]
  refine Reaches.mono_pre (by simp only [show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, BitVec.add_assoc]; sep_cancel; exact Entails.refl _)
    (hStep 3 rb3 _ h3 fun rb4 h4 => ?_)
  simp only [show (3 : Fin 4).val = 3 from rfl, show ¬ (3 < 3) by decide, ↓reduceIte]
  have hgoal := hcont rb4 h4
  rw [range4_map_flatten, ← merge_4x384 (sp + dstOff) _ _ _ _
      (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _)] at hgoal
  unfold polyVec4Sep at hgoal
  simp only [Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc] at hgoal ⊢
  exact Reaches.mono_pre (by sep_perm) hgoal

private theorem split_uninit_0040 (sp : BitVec 64) :
    ptsToUninit (sp + 0x0040#64) 0x2190 =
      (ptsToUninit (sp + 0x0040#64) 0x0900 ∗ ptsToUninit (sp + 0x0940#64) 16 ∗
       ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700) := by
  rw [show (0x2190 : Nat) = 0x0900 + (16 + (0x0180 + 0x1700)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_51d0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x51d0#64) 0x1190 =
      (ptsToUninit (sp + 0x51d0#64) 16 ∗ ptsToUninit (sp + 0x51e0#64) 16 ∗
       ptsToUninit (sp + 0x51f0#64) 0x0060 ∗ ptsToUninit (sp + 0x5250#64) 0x0600 ∗
       ptsToUninit (sp + 0x5850#64) 16 ∗ ptsToUninit (sp + 0x5860#64) 16 ∗
       ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗
       ptsToUninit (sp + 0x5d50#64) 0x0480 ∗ ptsToUninit (sp + 0x61d0#64) 0x0180 ∗
       ptsToUninit (sp + 0x6350#64) 0x0010) := by
  rw [show (0x1190 : Nat) = 16 + (16 + (0x0060 + (0x0600 + (16 + (16 + (0x0360 + (0x0180 + (0x0480 + (0x0180 + 0x0010))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_uninit_0040_to_5250 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x0040#64) 0x0900 ∗ ptsToUninit (sp + 0x0940#64) 16 ∗
     ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
     ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
     ptsToUninit (sp + 0x49d0#64) 0x0800 ∗ ptsToUninit (sp + 0x51d0#64) 16 ∗
     ptsToUninit (sp + 0x51e0#64) 16 ∗ ptsToUninit (sp + 0x51f0#64) 0x0060) =
      ptsToUninit (sp + 0x0040#64) 0x5210 := by
  rw [show (0x5210 : Nat) = 0x0900 + (16 + (0x0180 + (0x1700 + (0x0800 + (0x2000 + (0x0800 + (16 + (16 + 0x0060)))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_pk_bytes (base : BitVec 64) (tEnc : List (BitVec 8)) (v0 v1 : BitVec 128)
    (htLen : tEnc.length = 0x600) :
    (ptsTo base .full tEnc ∗ ptsTo (base + 0x600#64) .full (leBytes128 v0) ∗
     ptsTo (base + 0x610#64) .full (leBytes128 v1)) =
      ptsTo base .full (tEnc ++ (leBytes128 v0 ++ leBytes128 v1)) := by
  rw [ptsTo_append (by simp [htLen]), htLen, ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
/-- Full `0-sorry` verification of `+0x6e3c .. +0x7178` under canonicality `< mlkemQ` of `sHat` and `tHat`. -/
private theorem kg_trackD_encode_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {remCap : Nat} {rho : List (BitVec 8)}
    {sHat tHat : Array Poly} {sHat16 tHat16 : Fin 4 → Poly16}
    {rb4 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrho : rho.length = 32) (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (_hrem : 1136 ≤ remCap) (hrb_sp : rb4.sp = sp) (hrb_fp : rb4.x29 = sp + 0x63a0#64)
    (hsHat : Vec4Represents 1664 sHat16 sHat) (htHat : Vec4Represents 1664 tHat16 tHat)
    (hsHat_lt : ∀ i : Fin 4, ∀ idx < 256, (sHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (htHat_lt : ∀ i : Fin 4, ∀ idx < 256, (tHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (hcont :
      let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
      let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
      ∀ (rb5 : MachineRegs), rb5.sp = sp → rb5.x29 = sp + 0x63a0#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7178#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow sp remCap ∗
           kgHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x5210 ∗
           ptsTo (sp + 0x5250#64) .full pk ∗ ptsToUninit (sp + 0x5870#64) 0x0360 ∗
           ptsTo (sp + 0x5bd0#64) .full skPke ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e3c#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp remCap ∗
       kgHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x2190 ∗
       polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗ ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
       polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗ ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post := by
  rcases bytes32_exists_pair hrho with ⟨vRho0, vRho1, hrho_eq⟩
  have hrho_take : rho.take 16 = leBytes128 vRho0 := by
    rw [hrho_eq, List.take_append_of_le_length (by rw [AtomSep.length_leBytes128]),
      List.take_of_length_le (by rw [AtomSep.length_leBytes128])]
  have hrho_drop : rho.drop 16 = leBytes128 vRho1 := by
    rw [hrho_eq, List.drop_append_of_le_length (by rw [AtomSep.length_leBytes128]),
      List.drop_of_length_le (by rw [AtomSep.length_leBytes128]), List.nil_append]
  refine reaches_with_kg_code ?_
  rw [split_uninit_0040 sp, split_uninit_51d0 sp]; unfold kgHeaderSep; rw [hrho_drop, hrho_take]
  -- 1. Unswap `rho` & `memset(sp + 0x5250, 0, 0x600)` (`+0x6e3c .. +0x6e64`):
  refine reaches_enter_kg_subAtom (start := 0x6e3c) (len := 0x24) kgPre1SubAtom rfl (kg_slice_eq (rel := 0x000)) fun plP1 hlinkP1 => ?_
  cases rb4; rename_i simd4; cases simd4; dsimp only at hrb_sp hrb_fp ⊢; cases hrb_sp.symm; subst hrb_fp
  kp_sub_steps to 0x24; refine with_kg_regs fun rbP1 hrbP1 => ?_
  refine reaches_exit_kg_subAtom kgPre1SubAtom rfl hlinkP1 (endOff := 0x6e60) ?_
  have hkP1 : KgKeep sp (sp + 0x5250#64) rbP1.x20 rbP1.x21 rbP1.x22 rbP1.x23 rbP1.x24 rbP1.x25 rbP1.x26 rbP1 := by
    subst hrbP1; exact ⟨rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memset_uninit hpl (dst := sp + 0x5250#64) (len := 0x600)
      (hpl.veneerAt_none (off := 0x6e60)) hsp16 (kg_sp_off_len_bound hsp_bnd 0x5250 0x600) hkP1
      (by subst hrbP1; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbP1; rfl) (by subst hrbP1; rfl) (hw := kg_bl_word_eq (rel := 0x024))
      (hcont := fun rbM1 hkM1 => ?_))
  refine reaches_forget_at replicate_0x600_len (addr := sp + 0x5250#64) ?_
  -- 2. Setup loop 1 & run 4× `serialize_12` on `tHat` (`+0x6e64 .. +0x6fdc`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6e64) (len := 0x30) kgInit1SubAtom rfl (kg_slice_eq (rel := 0x028)) fun plI1 hlinkI1 => ?_)
  rcases hkM1 with ⟨hsp, hfp, h19, _, _, _, _, _, _, _⟩
  cases rbM1; rename_i simdM1; cases simdM1; dsimp only at hsp hfp h19 ⊢; cases hsp.symm; subst hfp h19
  kp_sub_steps to 0x30; refine with_kg_regs fun rbI1 hrbI1 => ?_
  refine reaches_exit_kg_subAtom kgInit1SubAtom rfl hlinkI1 (endOff := 0x6e94) ?_
  have hInv1_0 : (∃ x26v, KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 0)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * 0) + 0x10#64) (0x2000#64 + BitVec.ofNat 64 (0x200 * 0))
      (sp + 0x950#64) 0x180#64 0x2800#64 x26v rbI1) ∧ rbI1.simd.v5 = dup8x16 0x0d01#16 := by
    subst hrbI1
    exact ⟨⟨_, ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]; congr 1,
      rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_loop4_all (srcOff := 0x49d0#64) (dstOff := 0x5250#64) (stgOff := 0x5bd0#64)
      (loopOff := 0x6e94#64) (exitOff := 0x6fdc#64) (vec16 := tHat16) (vec := tHat)
      (Inv := fun k rb => (∃ x26v, KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 k)
        (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * k) + 0x10#64) (0x2000#64 + BitVec.ofNat 64 (0x200 * k))
        (sp + 0x950#64) 0x180#64 0x2800#64 x26v rb) ∧ rb.simd.v5 = dup8x16 0x0d01#16)
      hInv1_0
      (fun i rb R' ⟨⟨x26v, hk⟩, hv5⟩ hNext =>
        step_kg_outer1_iter hpl i hsp16 hsp_bnd (htHat i).1 (htHat i).2 (htHat_lt i) hk hv5
          fun rb' hk' hv5' => hNext rb' ⟨⟨_, hk'⟩, hv5'⟩)
      fun rbL1 ⟨⟨_, hkL1⟩, _⟩ => ?_)
  -- 3. Copy `rho` & `memset(sp + 0x5bd0, 0, 0x600)` (`+0x6fdc .. +0x7008`):
  rcases hkL1 with ⟨hspL1, hfpL1, _⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6fdc) (len := 0x28) kgPre2SubAtom rfl (kg_slice_eq (rel := 0x1a0)) fun plP2 hlinkP2 => ?_)
  cases rbL1; rename_i simdL1; cases simdL1; dsimp only at hspL1 hfpL1 ⊢; cases hspL1.symm; subst hfpL1
  kp_sub_steps to 0x28; refine with_kg_regs fun rbP2 hrbP2 => ?_
  refine reaches_exit_kg_subAtom kgPre2SubAtom rfl hlinkP2 (endOff := 0x7004) ?_
  have hmerge5bd0 : (ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗ ptsToUninit (sp + 0x5d50#64) 0x0480) =
      ptsToUninit (sp + 0x5bd0#64) 0x0600 := by
    rw [show (0x0600 : Nat) = 0x0180 + 0x0480 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hkP2 : KgKeep sp (sp + 0x5bd0#64) rbP2.x20 rbP2.x21 rbP2.x22 rbP2.x23 rbP2.x24 rbP2.x25 rbP2.x26 rbP2 := by
    subst hrbP2; exact ⟨rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sep_rw [hmerge5bd0]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_memset_uninit hpl (dst := sp + 0x5bd0#64) (len := 0x600)
      (hpl.veneerAt_none (off := 0x7004)) hsp16 (kg_sp_off_len_bound hsp_bnd 0x5bd0 0x600) hkP2
      (by subst hrbP2; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
      (by subst hrbP2; rfl) (by subst hrbP2; rfl) (hw := kg_bl_word_eq (rel := 0x1c8))
      (hcont := fun rbM2 hkM2 => ?_))
  refine reaches_forget_at replicate_0x600_len (addr := sp + 0x5bd0#64) ?_
  -- 4. Setup loop 2 & run 4× `serialize_12` on `sHat` (`+0x7008 .. +0x7178`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x7008) (len := 0x28) kgInit2SubAtom rfl (kg_slice_eq (rel := 0x1cc)) fun plI2 hlinkI2 => ?_)
  rcases hkM2 with ⟨hsp, hfp, h19, _, _, _, _, _, _, _⟩
  cases rbM2; rename_i simdM2; cases simdM2; dsimp only at hsp hfp h19 ⊢; cases hsp.symm; subst hfp h19
  kp_sub_steps to 0x28; refine with_kg_regs fun rbI2 hrbI2 => ?_
  refine reaches_exit_kg_subAtom kgInit2SubAtom rfl hlinkI2 (endOff := 0x7030) ?_
  have hInv2_0 : (∃ x25v x26v, KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * 0))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * 0) + 0x10#64) (sp + 0x950#64) 0x180#64
      (BitVec.ofNat 64 0) x25v x26v rbI2) ∧ rbI2.simd.v5 = dup8x16 0x0d01#16 := by
    subst hrbI2
    exact ⟨⟨_, _, ⟨rfl, rfl, rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]; congr 1,
      rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_loop4_all (srcOff := 0x21d0#64) (dstOff := 0x5bd0#64) (stgOff := 0x61d0#64)
      (loopOff := 0x7030#64) (exitOff := 0x7178#64) (vec16 := sHat16) (vec := sHat)
      (Inv := fun k rb => (∃ x25v x26v, KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * k))
        (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * k) + 0x10#64) (sp + 0x950#64) 0x180#64
        (BitVec.ofNat 64 k) x25v x26v rb) ∧ rb.simd.v5 = dup8x16 0x0d01#16)
      hInv2_0
      (fun i rb R' ⟨⟨x25v, x26v, hk⟩, hv5⟩ hNext =>
        step_kg_outer2_iter hpl i hsp16 hsp_bnd (hsHat i).1 (hsHat i).2 (hsHat_lt i) hk hv5
          fun rb' hk' hv5' => hNext rb' ⟨⟨_, _, hk'⟩, hv5'⟩)
      fun rb5 ⟨⟨_, _, hk5⟩, _⟩ => ?_)
  -- 5. Release temporary slots, merge `pk` and uninit ranges:
  refine reaches_bupd_at (polyVec4Sep_to_uninit (sp + 0x21d0#64) sHat16) ?_
  refine reaches_bupd_at (polyVec4Sep_to_uninit (sp + 0x49d0#64) tHat16) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 (dup8x16 0x0d01#16)) (addr := sp + 0x0940#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vRho0) (addr := sp + 0x51d0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vRho1) (addr := sp + 0x51e0#64) ?_
  refine reaches_drop_kg_code (hcont rb5 hk5.1 hk5.2.1) ?_
  have htEncLen : (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten).length = 0x600 := by
    rw [range4_map_flatten]; simp
  have hmerge61d0 : (ptsToUninit (sp + 0x61d0#64) 0x0180 ∗ ptsToUninit (sp + 0x6350#64) 0x0010) =
      ptsToUninit (sp + 0x61d0#64) 0x0190 := by
    rw [show (0x0190 : Nat) = 0x0180 + 0x0010 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold kgHeaderSep
  rw [hrho_drop, hrho_take, hrho_eq, ← merge_pk_bytes (sp + 0x5250#64) _ vRho0 vRho1 htEncLen,
      ← merge_uninit_0040_to_5250 sp, ← hmerge61d0]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

/-- Discharges `TrackDEncodeSpec` (`+0x6e3c → +0x7178`). -/
theorem kg_trackD_encode_ok : TrackDEncodeSpec :=
  ⟨kg_trackD_encode_core⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode
