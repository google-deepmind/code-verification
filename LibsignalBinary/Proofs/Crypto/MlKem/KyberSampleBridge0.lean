/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import

/-!
# Call Steppers, Byte-Slice Splits, & 4-Lane Termination Bridges (`KyberSampleBridge0`)

Provides `memset` / `memcpy` `call26` Hoare step combinators against `VerifiedLibraries.MuslRust`,
exact byte-slice split/merge lemmas (`32`-B seed `rho`, `2176`-B `slots4`, `16`-B <-> `2 × 8`-B),
and the 4-lane `Shake128MatrixTerminates rho 4` row-termination witness and `RejSlotClampedInv`
stepping lemmas for `neon::kyber_encapsulate` and `neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0

open Arm64 (word32OfBytesLE word64OfBytesLE word128OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Reaches AbiCallOk CalleeSavedPreserved
  regsOwn ptsTo ptsToUninit StackBelow emp
)
open AtomSep.ObjLink (
  AtomId CodeAtom ObjDataAtom LinkPlacement RelocSite relocSiteAt
  CodeAtomLoaded RODataAtomLoaded
)
open CryptoGames.MLKEM (Shake128MatrixTerminates)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (shiftPl)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  parseRej12Candidates shake128FirstBlocks shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_replicate_zero
  rejChunksFoldPure clampSampled
  RejSlotClampedInv rejSlotClampedInv_init
  shake128FirstBlocks_length shake128BlockAt_length
  parseRej12Candidates_shake128FirstBlocks_succ
  parseRej12Candidates_shake128_mono
  extra_lt_of_lt256 Shake128MatrixTerminates_seed_len32
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (leBytes128_eq_lanes64)

/-! ## 1. Separation-Logic Tail Rewriting & General `ptsTo -> ptsToUninit` Frame Update -/

theorem reaches_rw_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rTail rTail' : SepProp} {post : BitVec 64 → SepProp}
    (heq : rTail = rTail')
    (hcont : Reaches onExit pc (ctx ∗ regsAtom ∗ rTail') post) :
    Reaches onExit pc (ctx ∗ regsAtom ∗ rTail) post := by
  rw [heq]; exact hcont

theorem bupd_uninit_at_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rTail RAfter : SepProp} {addr : BitVec 64}
    {bs : List (BitVec 8)} {len : Nat} {post : BitVec 64 → SepProp}
    (hlen : bs.length = len)
    (hpull : rTail = ptsTo addr .full bs ∗ RAfter)
    (hcont : Reaches onExit pc (ctx ∗ regsAtom ∗ (ptsToUninit addr len ∗ RAfter)) post) :
    Reaches onExit pc (ctx ∗ regsAtom ∗ rTail) post := by
  rw [hpull]
  have hb : (ctx ∗ regsAtom ∗ (ptsTo addr .full bs ∗ RAfter)) ⊢
      |==> (ctx ∗ regsAtom ∗ (ptsToUninit addr len ∗ RAfter)) := by
    have h0 := AtomSep.ptsTo_uninit_of_full addr bs
    rw [hlen] at h0
    exact (AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_mono_right regsAtom
      ((AtomSep.sepConj_mono_left RAfter h0).trans (AtomSep.bupd_frame_r _ RAfter)))).trans
      ((AtomSep.sepConj_mono_right ctx (AtomSep.bupd_frame_l regsAtom _)).trans
        (AtomSep.bupd_frame_l ctx _))
  exact Reaches.bupd_left hb hcont

/-! ## 2. `memset` & `memcpy` Relocated `call26` Steppers (`VerifiedLibraries.MuslRust`) -/

theorem step_sample_memset_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rb : MachineRegs} {dst : BitVec 64} {len : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemset : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl)
    (hsym : pl.symAddr "memset" = pl.atomAddr VerifiedLibraries.MuslRust.memsetAtom.id)
    (hven : pl.veneerAt atom.id off = none)
    (hrel : relocSiteAt atom.relocs off = some ⟨off, .call26, .sym "memset" false, 0⟩)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst)
    (hx1 : rb.x1.truncate 8 = 0#8)
    (hx2 : rb.x2.toNat = len)
    (hbnd : dst.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → rb'.x0 = dst →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ (ptsTo dst .full (List.replicate len 0#8) ∗ R))
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ (ptsToUninit dst len ∗ R))
      post := by
  have hok0 := VerifiedLibraries.MuslRust.memset_uninit_sym_ok (onExit := onExit) hsym
  have hok1 : AbiCallOk onExit (pl.callTarget atom.id off (.sym "memset" false))
      ctx VerifiedLibraries.MuslRust.memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none pl atom.id off _ hven]
    exact AbiCallOk.mono_ctx hmemset hok0
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ (ptsToUninit dst len ∗ R)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
          VerifiedLibraries.MuslRust.memsetUninitSpec.pre rb ∗ R) := by
    dsimp only [VerifiedLibraries.MuslRust.memsetUninitSpec]
    rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj, hx0, hx2]
    have hp : ptsToUninit dst len ⊢
        (⌜dst.toNat + len ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len) :=
      AtomSep.pure_sepConj_intro_left hbnd (AtomSep.Entails.refl _)
    exact AtomSep.sepConj_mono_right ctx
      (AtomSep.sepConj_mono_right (regsOwn rb) (AtomSep.sepConj_mono_left R hp))
  refine Reaches.mono_pre hpre_eq ?_
  refine AtomSep.ObjLink.step_atom_call26_frameX30
    VerifiedLibraries.MuslRust.memsetUninitSpec_frameX30
    hcode hrel rfl rfl rfl hw0 halign_atom hsp (Nat.le_refl 0) hok1 ?_
  intro rb' hcs
  dsimp only [VerifiedLibraries.MuslRust.memsetUninitSpec]
  rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj, AtomSep.atomAddr_add_off_add4, hx0, hx1, hx2]
  have hpost_reord :
      (ctx ∗ (regsOwn rb' ∗ ((ptsTo dst .full (List.replicate len 0#8) ∗ ⌜rb'.x0 = dst⌝) ∗ R))) =
        (⌜rb'.x0 = dst⌝ ∗ (ctx ∗ (regsOwn rb' ∗ (ptsTo dst .full (List.replicate len 0#8) ∗ R)))) := by
    rw [AtomSep.sepConj_comm (ptsTo dst .full (List.replicate len 0#8)) (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) (ptsTo dst .full (List.replicate len 0#8)) R,
        ← AtomSep.sepConj_assoc (regsOwn rb') (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_comm (regsOwn rb') (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) (regsOwn rb'),
        ← AtomSep.sepConj_assoc ctx (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_comm ctx (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) ctx]
  rw [hpost_reord]
  exact Reaches.pure_left fun hx0' => hcont rb' hcs hx0'

theorem step_sample_memcpy_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rb : MachineRegs} {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {len : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hsym : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id)
    (hven : pl.veneerAt atom.id off = none)
    (hrel : relocSiteAt atom.relocs off = some ⟨off, .call26, .sym "memcpy" false, 0⟩)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst)
    (hx1 : rb.x1 = src)
    (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → rb'.x0 = dst →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ (ptsTo dst .full srcBs ∗ (ptsTo src dq srcBs ∗ R)))
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ (ptsToUninit dst len ∗ (ptsTo src dq srcBs ∗ R)))
      post := by
  have hok0 := VerifiedLibraries.MuslRust.memcpy_uninit_sym_ok (onExit := onExit) dq srcBs hsym
  have hok1 : AbiCallOk onExit (pl.callTarget atom.id off (.sym "memcpy" false))
      ctx (VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none pl atom.id off _ hven]
    exact AbiCallOk.mono_ctx hmemcpy hok0
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ (ptsToUninit dst len ∗ (ptsTo src dq srcBs ∗ R))) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
          (VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs).pre rb ∗ R) := by
    dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec]
    rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj, hx0, hx1, hx2,
        ← AtomSep.sepConj_assoc (ptsToUninit dst len) (ptsTo src dq srcBs) R]
    have hp : (ptsToUninit dst len ∗ ptsTo src dq srcBs) ⊢
        (⌜srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
          (ptsToUninit dst len ∗ ptsTo src dq srcBs)) :=
      AtomSep.pure_sepConj_intro_left ⟨hlen, hdst_bnd, hsrc_bnd⟩ (AtomSep.Entails.refl _)
    exact AtomSep.sepConj_mono_right ctx
      (AtomSep.sepConj_mono_right (regsOwn rb) (AtomSep.sepConj_mono_left R hp))
  refine Reaches.mono_pre hpre_eq ?_
  refine AtomSep.ObjLink.step_atom_call26_frameX30
    (VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30 dq srcBs)
    hcode hrel rfl rfl rfl hw0 halign_atom hsp (Nat.le_refl 0) hok1 ?_
  intro rb' hcs
  dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec]
  rw [AtomSep.stackBelow_zero, AtomSep.emp_sepConj, AtomSep.atomAddr_add_off_add4, hx0, hx1]
  have hpost_reord :
      (ctx ∗ (regsOwn rb' ∗
        ((ptsTo dst .full srcBs ∗ (ptsTo src dq srcBs ∗ ⌜rb'.x0 = dst⌝)) ∗ R))) =
        (⌜rb'.x0 = dst⌝ ∗
          (ctx ∗ (regsOwn rb' ∗ (ptsTo dst .full srcBs ∗ (ptsTo src dq srcBs ∗ R))))) := by
    rw [AtomSep.sepConj_comm (ptsTo src dq srcBs) (⌜rb'.x0 = dst⌝),
        ← AtomSep.sepConj_assoc (ptsTo dst .full srcBs) (⌜rb'.x0 = dst⌝) (ptsTo src dq srcBs),
        AtomSep.sepConj_comm (ptsTo dst .full srcBs) (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) (ptsTo dst .full srcBs) (ptsTo src dq srcBs),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝)
          (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) R,
        AtomSep.sepConj_assoc (ptsTo dst .full srcBs) (ptsTo src dq srcBs) R,
        ← AtomSep.sepConj_assoc (regsOwn rb') (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_comm (regsOwn rb') (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) (regsOwn rb'),
        ← AtomSep.sepConj_assoc ctx (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_comm ctx (⌜rb'.x0 = dst⌝),
        AtomSep.sepConj_assoc (⌜rb'.x0 = dst⌝) ctx]
  rw [hpost_reord]
  exact Reaches.pure_left fun hx0' => hcont rb' hcs hx0'

theorem step_sample_memcpy_overwrite {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rb : MachineRegs} {dst src : BitVec 64} {dq : Dfrac}
    {oldBs srcBs : List (BitVec 8)} {len : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hsym : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id)
    (hven : pl.veneerAt atom.id off = none)
    (hrel : relocSiteAt atom.relocs off = some ⟨off, .call26, .sym "memcpy" false, 0⟩)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst)
    (hx1 : rb.x1 = src)
    (hx2 : rb.x2.toNat = len)
    (hold : oldBs.length = len)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → rb'.x0 = dst →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ (ptsTo dst .full srcBs ∗ (ptsTo src dq srcBs ∗ R)))
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ (ptsTo dst .full oldBs ∗ (ptsTo src dq srcBs ∗ R)))
      post :=
  bupd_uninit_at_tail hold rfl
    (step_sample_memcpy_uninit hcode hmemcpy hsym hven hrel hw0 halign_atom hsp
      hx0 hx1 hx2 hlen hdst_bnd hsrc_bnd hcont)

/-! ## 3. Exact Byte-Slice & Halfword-Slot Split/Merge Lemmas -/

theorem ptsTo_split32_16_16 {base : BitVec 64} {dq : Dfrac} {rho : List (BitVec 8)}
    (hrho : rho.length = 32) :
    ptsTo base dq rho =
      (ptsTo base dq (rho.take 16) ∗ ptsTo (base + 16#64) dq (rho.drop 16)) := by
  conv_lhs => rw [← List.take_append_drop 16 rho]
  have h16 : (rho.take 16).length = 16 := by simp [hrho]
  have hd16 : (rho.drop 16).length = 16 := by simp [hrho]
  rw [AtomSep.ptsTo_append (by rw [h16, hd16]; decide), h16]

@[simp] theorem word128OfBytesLE_take16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.take 16) 0 = word128OfBytesLE bs 0 := by
  have hgd : ∀ k < 16, (bs.take 16).getD k 0#8 = bs.getD k 0#8 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, Nat.zero_add]
  rw [hgd 0 (by decide), hgd 1 (by decide), hgd 2 (by decide), hgd 3 (by decide),
      hgd 4 (by decide), hgd 5 (by decide), hgd 6 (by decide), hgd 7 (by decide),
      hgd 8 (by decide), hgd 9 (by decide), hgd 10 (by decide), hgd 11 (by decide),
      hgd 12 (by decide), hgd 13 (by decide), hgd 14 (by decide), hgd 15 (by decide)]

@[simp] theorem word128OfBytesLE_drop16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.drop 16) 0 = word128OfBytesLE bs 16 := by
  have hgd : ∀ k : Nat, (bs.drop 16).getD k 0#8 = bs.getD (16 + k) 0#8 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, Nat.zero_add, Nat.add_assoc]
  rw [hgd 0, hgd 1, hgd 2, hgd 3, hgd 4, hgd 5, hgd 6, hgd 7,
      hgd 8, hgd 9, hgd 10, hgd 11, hgd 12, hgd 13, hgd 14, hgd 15]

theorem ptsTo_128_split64 (sp : BitVec 64) (off : Nat) (dq : Dfrac) (w : BitVec 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 w) =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes64 (lane64 w ⟨0, by decide⟩)) ∗
        ptsTo (sp + BitVec.ofNat 64 (off + 8)) dq (leBytes64 (lane64 w ⟨1, by decide⟩))) := by
  rw [leBytes128_eq_lanes64 w,
      AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
      AtomSep.length_leBytes64, AtomSep.atomAddr_add_off_add sp off 8]

theorem ptsTo_128_zero_split64 (sp : BitVec 64) (off : Nat) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
        ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 (BitVec.ofNat 64 0))) := by
  rw [ptsTo_128_split64]
  have h0 : lane64 0#128 ⟨0, by decide⟩ = BitVec.ofNat 64 0 := by decide
  have h1 : lane64 0#128 ⟨1, by decide⟩ = BitVec.ofNat 64 0 := by decide
  rw [h0, h1]

theorem replicate_2176_eq_four_slots544 (sp : BitVec 64) (baseOff : Nat) :
    ptsTo (sp + BitVec.ofNat 64 baseOff) .full (List.replicate 2176 0#8) =
      (ptsTo (sp + BitVec.ofNat 64 baseOff) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        (ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x220)) .full
            (packHalfwordsLE (List.replicate 272 0#16)) ∗
          (ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x440)) .full
              (packHalfwordsLE (List.replicate 272 0#16)) ∗
            ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x660)) .full
              (packHalfwordsLE (List.replicate 272 0#16))))) := by
  have hp : packHalfwordsLE (List.replicate 272 0#16) = List.replicate 544 0#8 :=
    packHalfwordsLE_replicate_zero 272
  rw [hp]
  have hsplit : List.replicate 2176 (0#8) =
      List.replicate 544 0#8 ++
        (List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8)) := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  have hl : (List.replicate 544 (0#8)).length = 544 := List.length_replicate
  rw [hsplit,
      AtomSep.ptsTo_append (by rw [List.length_append, List.length_append, hl]; decide), hl,
      AtomSep.atomAddr_add_off_add sp baseOff 544,
      AtomSep.ptsTo_append (by rw [List.length_append, hl]; decide), hl,
      AtomSep.atomAddr_add_off_add sp (baseOff + 544) 544,
      AtomSep.ptsTo_append (by rw [hl]; decide), hl,
      AtomSep.atomAddr_add_off_add sp (baseOff + 544 + 544) 544]

/-! ## 4. 4-Lane `RejSlotClampedInv` Stepping & `Shake128MatrixTerminates` Row Budget -/

theorem rej_init3_clamped {rho : List (BitVec 8)} (i j : Nat) {sqz3 : List (BitVec 8)}
    (hsqz : sqz3 = shake128FirstBlocks (shake128Seed rho i j) 3) :
    let res := rejChunksFoldPure sqz3 21 0 (List.replicate 272 0#16)
    RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) 3))
      (clampSampled res.1) res.2 := by
  subst hsqz
  intro res
  have hlen : (shake128FirstBlocks (shake128Seed rho i j) 3).length = 504 :=
    shake128FirstBlocks_length _ 3
  have hraw := (rejSlotClampedInv_init.1).step_chunks
    (shake128FirstBlocks (shake128Seed rho i j) 3) 21 (by omega)
  rw [List.nil_append, List.take_of_length_le (by omega)] at hraw
  exact hraw.clamp

theorem rej_extra1_clamped {rho : List (BitVec 8)} (i j extra : Nat)
    {d : Nat} {hws : List (BitVec 16)} {sqz1 : List (BitVec 8)}
    (hinv : RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))) d hws)
    (hsqz : sqz1 = shake128BlockAt (shake128Seed rho i j) (extra + 3)) :
    let res := rejChunksFoldPure sqz1 7 d hws
    RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) ((extra + 1) + 3)))
      (clampSampled res.1) res.2 := by
  subst hsqz
  intro res
  have hlen : (shake128BlockAt (shake128Seed rho i j) (extra + 3)).length = 168 :=
    shake128BlockAt_length _ _
  have hraw := (hinv.1).step_chunks
    (shake128BlockAt (shake128Seed rho i j) (extra + 3)) 7 (by omega)
  rw [List.take_of_length_le (by omega),
      ← parseRej12Candidates_shake128FirstBlocks_succ] at hraw
  exact hraw.clamp

/-- Joint 4-lane clamped slot invariant after `extra + 3` `SHAKE-128` blocks on row `i`. -/
@[expose] def RowClampedInv (rho : List (BitVec 8)) (i extra : Nat)
    (d0 d1 d2 d3 : Nat) (hws0 hws1 hws2 hws3 : List (BitVec 16)) : Prop :=
  RejSlotClampedInv
    (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i 0) (extra + 3))) d0 hws0 ∧
  RejSlotClampedInv
    (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i 1) (extra + 3))) d1 hws1 ∧
  RejSlotClampedInv
    (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i 2) (extra + 3))) d2 hws2 ∧
  RejSlotClampedInv
    (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i 3) (extra + 3))) d3 hws3

/-- Existence of a uniform extra-block budget `W` for all 4 columns `j ∈ {0, 1, 2, 3}` of row `i`. -/
theorem row_extra_budget_exists {rho : List (BitVec 8)} {i : Nat}
    (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32) (hi : i < 4) :
    ∃ W : Nat, ∀ j < 4,
      256 ≤ (parseRej12Candidates
        (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length := by
  obtain ⟨e0, he0⟩ := Shake128MatrixTerminates_seed_len32 hmat hrho hi (by decide : 0 < 4)
  obtain ⟨e1, he1⟩ := Shake128MatrixTerminates_seed_len32 hmat hrho hi (by decide : 1 < 4)
  obtain ⟨e2, he2⟩ := Shake128MatrixTerminates_seed_len32 hmat hrho hi (by decide : 2 < 4)
  obtain ⟨e3, he3⟩ := Shake128MatrixTerminates_seed_len32 hmat hrho hi (by decide : 3 < 4)
  refine ⟨max (max e0 e1) (max e2 e3), ?_⟩
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact Nat.le_trans he0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he2 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he3 (parseRej12Candidates_shake128_mono (by omega))

/-- Whenever not all 4 clamped counters have reached `256`, `extra < W` strictly. -/
theorem row_extra_lt_budget {rho : List (BitVec 8)} {i extra W d0 d1 d2 d3 : Nat}
    {hws0 hws1 hws2 hws3 : List (BitVec 16)}
    (hW : ∀ j < 4,
      256 ≤ (parseRej12Candidates
        (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length)
    (hinv : RowClampedInv rho i extra d0 d1 d2 d3 hws0 hws1 hws2 hws3)
    (hnot : ¬(d0 = 256 ∧ d1 = 256 ∧ d2 = 256 ∧ d3 = 256)) :
    extra < W := by
  rcases hinv with ⟨h0, h1, h2, h3⟩
  have hle0 := h0.sampled_le_256
  have hle1 := h1.sampled_le_256
  have hle2 := h2.sampled_le_256
  have hle3 := h3.sampled_le_256
  by_cases hd0 : d0 < 256
  · exact extra_lt_of_lt256 ((h0.lt256_iff).mp hd0) (hW 0 (by decide))
  · by_cases hd1 : d1 < 256
    · exact extra_lt_of_lt256 ((h1.lt256_iff).mp hd1) (hW 1 (by decide))
    · by_cases hd2 : d2 < 256
      · exact extra_lt_of_lt256 ((h2.lt256_iff).mp hd2) (hW 2 (by decide))
      · have hd3 : d3 < 256 := by omega
        exact extra_lt_of_lt256 ((h3.lt256_iff).mp hd3) (hW 3 (by decide))

/-! ## 5. Persistent Context Slicing for Relocation-Free & `Keccak` Sub-Atoms -/

@[expose] def shiftSegPl (pl : LinkPlacement) (segId : AtomId) (base : BitVec 64) : LinkPlacement :=
  { pl with atomAddr := fun id => if id = segId then base else pl.atomAddr id }

private theorem codeAtomRealizesWords_noReloc_pl (atom : CodeAtom) (hnorel : atom.relocs = [])
    (pl1 pl2 : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (aRest sRest : List (BitVec 8)),
      AtomSep.ObjLink.codeAtomRealizesWords atom pl1 base n off aRest sRest =
        AtomSep.ObjLink.codeAtomRealizesWords atom pl2 base n off aRest sRest
  | 0, _, _, _ => rfl
  | 1, off, aRest, sRest => by
    simp [AtomSep.ObjLink.codeAtomRealizesWords, AtomSep.ObjLink.relocSiteAt, hnorel]
  | k + 2, off, aRest, sRest => by
    have ih := codeAtomRealizesWords_noReloc_pl atom hnorel pl1 pl2 base (k + 1) (off + 4)
      (aRest.drop 4) (sRest.drop 4)
    simp only [AtomSep.ObjLink.codeAtomRealizesWords, AtomSep.ObjLink.relaxableAdrpAddAt,
      AtomSep.ObjLink.relaxableGotPairAt, AtomSep.ObjLink.relaxableTlsIePairAt,
      AtomSep.ObjLink.relocSiteAt, hnorel, List.find?_nil]
    rw [ih]

private theorem dataAtomRealizesBytes_noReloc_pl (atom : ObjDataAtom) (hnorel : atom.relocs = [])
    (pl1 pl2 : LinkPlacement) (base : BitVec 64) :
    ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl1 base fuel off aRest sRest =
        AtomSep.ObjLink.dataAtomRealizesBytes atom pl2 base fuel off aRest sRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, aRest, sRest => by
    by_cases hge : off ≥ atom.size
    · simp [AtomSep.ObjLink.dataAtomRealizesBytes, hge]
    · have ih := dataAtomRealizesBytes_noReloc_pl atom hnorel pl1 pl2 base fuel (off + 1)
        aRest.tail sRest.tail
      simp only [AtomSep.ObjLink.dataAtomRealizesBytes, hge, ↓reduceIte,
        AtomSep.ObjLink.relocSiteAt, hnorel, List.find?_nil]
      rw [ih]

theorem codeAtomLoaded_shiftPl_eq_shiftSegPl {seg : CodeAtom} (hnorel : seg.relocs = [])
    (pl : LinkPlacement) (base : BitVec 64) :
    CodeAtomLoaded seg (shiftPl pl base) = CodeAtomLoaded seg (shiftSegPl pl seg.id base) := by
  have haddr : (shiftSegPl pl seg.id base).atomAddr seg.id = base := by
    simp [shiftSegPl]
  have hslice : ∀ s,
      AtomSep.ObjLink.codeAtomRealizesSlice seg (shiftPl pl base) s =
        AtomSep.ObjLink.codeAtomRealizesSlice seg (shiftSegPl pl seg.id base) s := by
    intro s
    unfold AtomSep.ObjLink.codeAtomRealizesSlice
    dsimp only [shiftPl]
    rw [haddr, codeAtomRealizesWords_noReloc_pl seg hnorel]
  unfold CodeAtomLoaded
  have haddr_sh : (shiftPl pl base).atomAddr seg.id = base := rfl
  rw [haddr_sh, haddr]
  congr 1; funext s; rw [hslice s]

theorem roDataAtomLoaded_shiftSegPl_eq {datom : ObjDataAtom} (hnorel : datom.relocs = [])
    {segId : AtomId} (hne : datom.id ≠ segId)
    (pl : LinkPlacement) (base : BitVec 64) :
    RODataAtomLoaded datom (shiftSegPl pl segId base) = RODataAtomLoaded datom pl := by
  have haddr : (shiftSegPl pl segId base).atomAddr datom.id = pl.atomAddr datom.id := by
    simp [shiftSegPl, hne]
  have hslice : ∀ s,
      AtomSep.ObjLink.dataAtomRealizesSlice datom (shiftSegPl pl segId base) s =
        AtomSep.ObjLink.dataAtomRealizesSlice datom pl s := by
    intro s
    unfold AtomSep.ObjLink.dataAtomRealizesSlice
    rw [haddr]; dsimp only
    rw [dataAtomRealizesBytes_noReloc_pl datom hnorel]
  unfold RODataAtomLoaded
  rw [haddr]
  congr 1; funext s; rw [hslice s]

/-- Enter a `subAtom` segment `seg` at `startOff`, preserving persistent `ctx` at the tail of `rTail`. -/
theorem enter_seg_block {onExit : ProcessOutcome → Prop} {ctx rTail : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + 0#64)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        (regsOwn rb ∗ (rTail ∗ ctx)))
      post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ rTail)) post := by
  let plSub := shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
  have hdup : ctx ⊢ (CodeAtomLoaded seg plSub ∗ ctx) :=
    AtomSep.extract_pers (AtomSep.Entails.trans hcode hsub)
  have hpre : (ctx ∗ (regsOwn rb ∗ rTail)) ⊢
      (CodeAtomLoaded seg plSub ∗ (regsOwn rb ∗ (rTail ∗ ctx))) := by
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left (regsOwn rb ∗ rTail) hdup) ?_
    rw [AtomSep.sepConj_assoc (CodeAtomLoaded seg plSub) ctx (regsOwn rb ∗ rTail),
        AtomSep.sepConj_comm ctx (regsOwn rb ∗ rTail),
        AtomSep.sepConj_assoc (regsOwn rb) rTail ctx]
    exact AtomSep.Entails.refl _
  have hpc : pl.atomAddr parent.id + BitVec.ofNat 64 startOff =
      plSub.atomAddr seg.id + 0#64 := (BitVec.add_zero _).symm
  rw [hpc]
  exact Reaches.mono_pre hpre hstep

/-- Exit a `subAtom` segment `seg` (`startOff + relOff`), restoring `ctx` to the front. -/
theorem exit_seg_block {onExit : ProcessOutcome → Prop} {ctx rTail' : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ rTail')) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id +
        BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        (regsOwn rb' ∗ (rTail' ∗ ctx)))
      post := by
  let plSub := shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
  have hpc : plSub.atomAddr seg.id + BitVec.ofNat 64 relOff =
      pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff) :=
    AtomSep.atomAddr_add_off_add (pl.atomAddr parent.id) startOff relOff
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_elim_right (CodeAtomLoaded seg plSub) (regsOwn rb' ∗ (rTail' ∗ ctx))) ?_
  rw [← AtomSep.sepConj_assoc (regsOwn rb') rTail' ctx,
      AtomSep.sepConj_comm (regsOwn rb' ∗ rTail') ctx]
  exact AtomSep.Entails.refl _

/-- Exit a `subAtom` segment on a backward branch (`startOff - backOff`, with `backOff ≤ startOff`). -/
theorem exit_seg_block_back {onExit : ProcessOutcome → Prop} {ctx rTail' : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff backOff : Nat)
    (hle : backOff ≤ startOff)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff - backOff))
      (ctx ∗ (regsOwn rb' ∗ rTail')) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id -
        BitVec.ofNat 64 backOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗
        (regsOwn rb' ∗ (rTail' ∗ ctx)))
      post := by
  let plSub := shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
  have hpc : plSub.atomAddr seg.id - BitVec.ofNat 64 backOff =
      pl.atomAddr parent.id + BitVec.ofNat 64 (startOff - backOff) := by
    dsimp only [plSub, shiftPl]
    have hsum : (startOff - backOff) + backOff = startOff := Nat.sub_add_cancel hle
    conv_lhs => rw [← hsum]
    rw [← AtomSep.atomAddr_add_off_add (pl.atomAddr parent.id) (startOff - backOff) backOff,
        BitVec.add_sub_cancel]
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_elim_right (CodeAtomLoaded seg plSub) (regsOwn rb' ∗ (rTail' ∗ ctx))) ?_
  rw [← AtomSep.sepConj_assoc (regsOwn rb') rTail' ctx,
      AtomSep.sepConj_comm (regsOwn rb' ∗ rTail') ctx]
  exact AtomSep.Entails.refl _

/-- Enter a 24-round `Keccak` `subAtom` `seg` at `startOff`, providing both
    `CodeAtomLoaded seg plSub` and `RODataAtomLoaded keccakRcAtom plSub`. -/
theorem step_keccak_block {onExit : ProcessOutcome → Prop}
    {ctx kMem rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hrc : ctx ⊢ RODataAtomLoaded keccakRcAtom pl)
    (hsub : CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hnorel : seg.relocs = [] := by rfl)
    (hne : keccakRcAtom.id ≠ seg.id := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      plSub = shiftSegPl pl seg.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff) →
      plSub.atomAddr keccakRcAtom.id = pl.atomAddr keccakRcAtom.id →
      Reaches onExit (plSub.atomAddr seg.id)
        (CodeAtomLoaded seg plSub ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom plSub ∗
          kMem ∗ (rAfter ∗ ctx))
        post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (kMem ∗ rAfter))) post := by
  let base := pl.atomAddr parent.id + BitVec.ofNat 64 startOff
  let plSub := shiftSegPl pl seg.id base
  have hseg_eq : CodeAtomLoaded seg (shiftPl pl base) = CodeAtomLoaded seg plSub :=
    codeAtomLoaded_shiftPl_eq_shiftSegPl hnorel pl base
  have hrc_eq : RODataAtomLoaded keccakRcAtom plSub = RODataAtomLoaded keccakRcAtom pl :=
    roDataAtomLoaded_shiftSegPl_eq rfl hne pl base
  have hrc_addr : plSub.atomAddr keccakRcAtom.id = pl.atomAddr keccakRcAtom.id := by
    simp [plSub, shiftSegPl, hne]
  have hseg_addr : plSub.atomAddr seg.id = base := by simp [plSub, shiftSegPl]
  have hctx1 : ctx ⊢ (CodeAtomLoaded seg plSub ∗ ctx) := by
    rw [← hseg_eq]
    exact AtomSep.extract_pers (AtomSep.Entails.trans hcode hsub)
  have hctx2 : ctx ⊢ (RODataAtomLoaded keccakRcAtom plSub ∗ ctx) := by
    rw [hrc_eq]
    exact AtomSep.extract_pers hrc
  have hctx_both : ctx ⊢
      (CodeAtomLoaded seg plSub ∗ (RODataAtomLoaded keccakRcAtom plSub ∗ ctx)) :=
    AtomSep.Entails.trans hctx1 (AtomSep.sepConj_mono_right _ hctx2)
  have hpre : (ctx ∗ (regsOwn rb ∗ (kMem ∗ rAfter))) ⊢
      (CodeAtomLoaded seg plSub ∗ (regsOwn rb ∗ (RODataAtomLoaded keccakRcAtom plSub ∗
        (kMem ∗ (rAfter ∗ ctx))))) := by
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hctx_both) ?_
    sep_perm
  dsimp only [base] at hseg_addr
  rw [← hseg_addr]
  exact Reaches.mono_pre hpre (hstep plSub rfl hrc_addr)

/-- Exit a 24-round `Keccak` `subAtom` `seg` (`startOff + relOff`), dropping `seg` and
    `keccakRcAtom` copies and restoring `ctx` to the front. -/
theorem exit_keccak_block {onExit : ProcessOutcome → Prop}
    {ctx kExitMem rAfter : SepProp}
    {parent seg : CodeAtom} {pl plSub : LinkPlacement} (startOff relOff : Nat)
    {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hpl : plSub = shiftSegPl pl seg.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff))
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff))
      (ctx ∗ (regsOwn rb' ∗ (kExitMem ∗ rAfter))) post) :
    Reaches onExit (plSub.atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg plSub ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom plSub ∗
        kExitMem ∗ (rAfter ∗ ctx)) post := by
  subst hpl
  have hseg_addr :
      (shiftSegPl pl seg.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id =
        pl.atomAddr parent.id + BitVec.ofNat 64 startOff := by
    simp [shiftSegPl]
  rw [hseg_addr, AtomSep.atomAddr_add_off_add (pl.atomAddr parent.id) startOff relOff]
  refine Reaches.mono_pre ?_ hcont
  let plS := shiftSegPl pl seg.id (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
  have hreord :
      (CodeAtomLoaded seg plS ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom plS ∗
        kExitMem ∗ (rAfter ∗ ctx)) ⊢
        ((CodeAtomLoaded seg plS ∗ RODataAtomLoaded keccakRcAtom plS) ∗
          (ctx ∗ (regsOwn rb' ∗ (kExitMem ∗ rAfter)))) := by
    sep_perm
  exact AtomSep.Entails.trans hreord
    (AtomSep.sepConj_elim_right
      (CodeAtomLoaded seg plS ∗ RODataAtomLoaded keccakRcAtom plS)
      (ctx ∗ (regsOwn rb' ∗ (kExitMem ∗ rAfter))))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
