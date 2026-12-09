/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track D Call, Sub-Atom, & Memory Slicing Combinators (`FromSeedEncodeCall`)

Proves `+0x6a6c .. +0x6fa8` of `generateKeypairAtom`:
1. `9 × 512`-B `A -> A^T` transpose staging + `0x1200`-B copy + `0x320`-B `memset` (`+0x6a6c .. +0x6b5c`),
2. `3 × serialize_12` on `tHat[0..2]` assembling `pk2` (`1,152` B) at `[sp + 0x2730 .. sp + 0x2bb0)` (`+0x6b5c .. +0x6f10`),
3. `pk = pk2 ++ rho` (`1,184` B), `SHA3-256(pk)` via `keccak2_136_06`, `z` load from `[seedPtr + 0x20 .. +0x40)`, and `0x1e60`-B `KeyPairUnpacked` copy (`+0x6f10 .. +0x6fa8`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepConj_elim_right bupd_frame_r
)
open AtomSep.ObjLink (
  CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt step_atom_call26_frameX30
)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok
  memcpyUninitSpec memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  vecSlotsFrom vecSlotsFrom_eq_ptsTo uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink generateKeypairAtom_len poly32Bytes poly32Bytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (
  add_aligned16_mod16 orr_0xc_eq_add polyAdd_getD_lt_mlkemQ
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep aMat9Sep polyVec3Sep polyVec3Sep_to_uninit Vec3Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (
  CalleeKeep tHat0Bytes tHat0SubAtom tHat1Bytes tHat1SubAtom tHat2Bytes tHat2SubAtom
  step_tHat0_loop step_tHat1_loop step_tHat2_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonLoadedCtx keccak2_136_06Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccak2_136_06SingleSpec
  keccak2_136_06SingleSpec_frameX30
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith sampleVecCbd2 vecDotNtt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Reusable Track D Memory, Alignment, Sub-Atom, & Call Combinators -/

theorem bv64_add_eq (a b : BitVec 64) : Add.add a b = a + b := rfl
theorem readReg64_zr8 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 8#5) = r.x8 := rfl
theorem readReg64_zr9 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 9#5) = r.x9 := rfl

theorem add_off_bv64 (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sp_add_toNat {sp : BitVec 64} {off : Nat}
    (hbnd : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hoff : off < 0x75b0 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]

theorem sp_off_len_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x75b0 ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [sp_add_toNat hbnd (by omega)]; omega

theorem bytes32_exists_pair {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ v0 v1 : BitVec 128, bs = leBytes128 v0 ++ leBytes128 v1 := by
  refine ⟨word128OfBytesLE bs 0, word128OfBytesLE (bs.drop 16) 0, ?_⟩
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h])]
  simp [List.take_of_length_le (by simp [h] : (bs.drop 16).length ≤ 16)]

theorem vecSlotsFrom_zero24_eq (sp : BitVec 64) (off : Nat)
    (hbnd : off + 384 ≤ 2 ^ 64 := by decide) :
    vecSlotsFrom sp .full (fun _ => 0#128) off 0 24 =
      ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate 384 0#8) := by
  rw [vecSlotsFrom_eq_ptsTo sp .full (fun _ => 0#128) off 0 24 hbnd]
  congr 1

theorem reaches_bupd_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B P Q : SepProp} {post : BitVec 64 → SepProp}
    (hab : A ⊢ |==> B) (hcont : Reaches onExit pc (B ∗ Q) post)
    (hperm : P ⊢ A ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hab) (bupd_frame_r _ _)) hcont)

theorem reaches_forget_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ Q) post)
    (hperm : P ⊢ ptsTo addr .full bs ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hu := ptsTo_uninit_of_full addr bs
  rw [hlen] at hu
  exact reaches_bupd_at hu hcont hperm

theorem ctx_genKp (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ CodeAtomLoaded generateKeypairAtom pl := by
  dsimp only [FromSeedLoadedCtx]; sep_cancel

theorem kpCtx_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) :
    AbiCallOk onExit (pl.symAddr "memset") (FromSeedLoadedCtx pl) memsetUninitSpec :=
  AbiCallOk.mono_ctx (by dsimp only [FromSeedLoadedCtx]; sep_cancel)
    (memset_uninit_sym_ok hpl.sym_memset)

theorem kpCtx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (FromSeedLoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (by dsimp only [FromSeedLoadedCtx, KeccakNeonLoadedCtx]; sep_cancel)
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem kpCtx_keccak2_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (FromSeedLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  AbiCallOk.mono_ctx (by dsimp only [FromSeedLoadedCtx]; sep_cancel)
    (hk.keccak2_136_06_single_ok onExit dqDesc dq p msg)

theorem reaches_with_kp_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post) :
    Reaches onExit pc (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine Reaches.dupl_pers ?_
  rw [show (FromSeedLoadedCtx pl ∗ FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) =
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) by sep_perm]
  exact Reaches.mono_pre (sepConj_mono_left _ (ctx_genKp pl)) h

theorem reaches_drop_kp_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) post)
    (hperm : Q ⊢ CodeAtomLoaded generateKeypairAtom pl ∗ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) :=
      by sep_frame) :
    Reaches onExit pc Q post :=
  Reaches.mono_pre (hperm.trans (sepConj_elim_right _ _)) h

theorem reaches_enter_kp_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hbs : bs = (generateKeypairAtom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink generateKeypairAtom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         CodeAtomLoaded generateKeypairAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ 30864 := by decide +kernel)
    (hrel : generateKeypairAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ P) post :=
  FromSeedSubBase.reaches_enter_named_subAtom sub hsub generateKeypairAtom_len hbs hbody
    hlen4 hstart4 (by decide +kernel) hbnd hrel

theorem reaches_exit_kp_subAtom {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink generateKeypairAtom pl start pl')
    (hend : start + stopOff = endOff := by decide)
    (hcont : Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q ⊢ CodeAtomLoaded generateKeypairAtom pl ∗ P' := by sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  exact FromSeedSubBase.reaches_exit_named_subAtom sub hsub hlink hend hcont rfl

theorem calleeKeep_of_cs {sp x19v x20v x21v x22v : BitVec 64} {rb rb' : MachineRegs}
    (hk : CalleeKeep sp x19v x20v x21v x22v rb) (hcs : CalleeSavedPreserved rb rb') :
    CalleeKeep sp x19v x20v x21v x22v rb' :=
  ⟨hcs.sp_eq.trans hk.1, hcs.x29_eq.trans hk.2.1, hcs.x19_eq.trans hk.2.2.1,
   hcs.x20_eq.trans hk.2.2.2.1, hcs.x21_eq.trans hk.2.2.2.2.1, hcs.x22_eq.trans hk.2.2.2.2.2⟩

theorem step_kp_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {dst src : BitVec 64} {len : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bv64_add_eq, BitVec.add_assoc])
    (hx0 : rb.x0 = dst := by simp only [bv64_add_eq, BitVec.add_assoc])
    (hx1 : rb.x1 = src := by simp only [bv64_add_eq, BitVec.add_assoc])
    (hx2 : rb.x2.toNat = len := by rfl)
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memcpy" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.callTarget generateKeypairAtom.id off r.target)
      (FromSeedLoadedCtx pl) (memcpyUninitSpec dq srcBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven, htgt]
    exact kpCtx_memcpy_uninit_ok hpl dq srcBs
  have hsp_rb : rb.sp = sp := hkeep.1
  have hsp_al : rb.sp.toNat % 16 = 0 := hsp_rb ▸ hsp16
  have hpure : srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by
    rw [hx0, hx1, hx2]; exact ⟨hlen, hdst_bnd, hsrc_bnd⟩
  have hpre : (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) ⊢
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (memcpyUninitSpec dq srcBs).pre rb ∗
       (CodeAtomLoaded generateKeypairAtom pl ∗ Q)) := by
    refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memcpyUninitSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 (memcpyUninitSpec_frameX30 dq srcBs) (ctx_genKp pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp_al (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memcpyUninitSpec]
  rw [hsp_rb, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q))
    (by sep_frame) ?_
  exact Reaches.pure_left fun _ => hcont rb' (calleeKeep_of_cs hkeep hcs)

theorem step_kp_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {dst : BitVec 64} {len : Nat}
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bv64_add_eq, BitVec.add_assoc])
    (hx0 : rb.x0 = dst := by simp only [bv64_add_eq, BitVec.add_assoc])
    (hx1 : rb.x1.truncate 8 = 0#8 := by rfl)
    (hx2 : rb.x2.toNat = len := by rfl)
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by decide)
    (htgt : r.target = .sym "memset" false := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.callTarget generateKeypairAtom.id off r.target)
      (FromSeedLoadedCtx pl) memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven, htgt]
    exact kpCtx_memset_uninit_ok hpl
  have hsp_rb : rb.sp = sp := hkeep.1
  have hsp_al : rb.sp.toNat % 16 = 0 := hsp_rb ▸ hsp16
  have hpure : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx2]; exact hdst_bnd
  have hpre : (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) ⊢
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ memsetUninitSpec.pre rb ∗
       (CodeAtomLoaded generateKeypairAtom pl ∗ Q)) := by
    refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memsetUninitSpec]
    rw [hsp_rb, hx0, hx2]
    sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 memsetUninitSpec_frameX30 (ctx_genKp pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp_al (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memsetUninitSpec]
  rw [hsp_rb, hx0, hx1, hx2]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q))
    (by sep_frame) ?_
  exact Reaches.pure_left fun _ => hcont rb' (calleeKeep_of_cs hkeep hcs)

theorem step_kp_keccak2_06_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr msgPtr out1 out2 : BitVec 64}
    (dqDesc dqMsg : Dfrac) (msg : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hcap : 1040 ≤ cap)
    (hlen_lt : msg.length < 2 ^ 32)
    (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bv64_add_eq, BitVec.add_assoc])
    (hx0 : rb.x0 = descPtr := by simp only [bv64_add_eq, BitVec.add_assoc])
    (hx1 : rb.x1 = out1 := by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.add_sub_assoc])
    (hx2 : rb.x2 = out2 := by simp only [bv64_add_eq, BitVec.add_assoc])
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by decide)
    (htgt : r.target = .atom keccak2_136_06Atom.id 0 := by decide)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide)
    (hnext : off + 4 = nextOff := by decide)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
         ptsTo msgPtr dqMsg msg ∗
         ptsTo out1 .full (sha3_256List msg) ∗
         ptsTo out2 .full (sha3_256List msg) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dqMsg msg ∗
        ptsToUninit out1 32 ∗ ptsToUninit out2 32 ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.callTarget generateKeypairAtom.id off r.target)
      (FromSeedLoadedCtx pl) (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven, htgt]
    simpa [LinkPlacement.targetBase] using kpCtx_keccak2_06_single_ok hk dqDesc dqMsg msgPtr msg
  have hsp_rb : rb.sp = sp := hkeep.1
  have hsp_al : rb.sp.toNat % 16 = 0 := hsp_rb ▸ hsp16
  have hpure : msg.length < 2 ^ 32 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 := ⟨hlen_lt, hmsg_bnd⟩
  have hpre : (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) ⊢
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg).pre rb ∗
       (CodeAtomLoaded generateKeypairAtom pl ∗ Q)) := by
    refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [keccak2_136_06SingleSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30
    (keccak2_136_06SingleSpec_frameX30 dqDesc dqMsg msgPtr msg) (ctx_genKp pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp_al hcap hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [keccak2_136_06SingleSpec]
  rw [hsp_rb, hx0, hx1, hx2]
  exact Reaches.mono_pre (by sep_frame) (hcont rb' (calleeKeep_of_cs hkeep hcs))


end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
