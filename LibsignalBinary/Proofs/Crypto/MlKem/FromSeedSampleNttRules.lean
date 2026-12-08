/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves

/-!
# `O(1)` `memset`/`memcpy` Call & Pair/Rate Store Step Lemmas (`FromSeedSampleNttRules`)

Pure non-meta step rules for `SampleNTT` (`+0x0044 .. +0x349c`) on `generateKeypairAtom`
(`LibsignalBinary`):
1. `step_kp_memset` / `step_kp_memcpy`: `O(1)` `call26` stepping via `step_call26_fast`
   preserving `List.replicate` without `sym_call` iota-unfolding,
2. `step_ldpQ128_twoSlots` / `step_stpQ128_twoSlots` / `step_stpQ128_twoUninit`:
   `O(1)` `ldp q` / `stp q` stepping on pairs of `16`-B `leBytes128` or `ptsToUninit` cells,
3. `step_strQ128_uninit` / `step_strD64_uninit` / `step_strX64_uninit`:
   `O(1)` rate-block stores into `ptsToUninit` (`16` B and `8` B).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules

open Arm64 (Reg VReg Instr AddrMode SimdMemSize MemWidth leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp SepPersistent Dfrac Entails Reaches AbiCallOk StackBelow CalleeSavedPreserved
  regsOwn ptsTo ptsToUninit ptsTo_append checkMemSPAligned evalMemReadFinish?
  step_atom_memRead_noReloc step_atom_memWrite_ptsTo_noReloc step_atom_memWrite_uninit_exact_noReloc
)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (
  memset_uninit_sym_ok memsetUninitSpec memsetUninitSpec_frameX30
  memcpy_uninit_sym_ok memcpyUninitSpec memcpyUninitSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  ctx_genKp ctx_memset ctx_memcpy
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (step_call26_fast)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (evalMemWrite_strQ128_addr)

/-! ## 1. `O(1)` `memset` / `memcpy` `call26` Rules (`step_kp_memset`, `step_kp_memcpy`) -/

/-- Caller/callee register merge after an AAPCS64 call, keeping `sp` and `x19..x29` from `pre`. -/
@[expose] def csRegs (pre post : MachineRegs) : MachineRegs :=
  { post with
    x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
    x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
    x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp }

theorem csRegs_eq_of_preserved {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = csRegs pre post := by
  rcases h with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp, _, _, _, _, _, _, _, _⟩
  cases post; dsimp only [csRegs] at *; subst_vars; rfl

theorem step_kp_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {off : Nat} {r : RelocSite}
    {P Frame : SepProp} {rb : MachineRegs} {cap len : Nat} {dst : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (htgt : r.target = .sym "memset" false := by decide)
    (hw0 : (word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1.truncate 8 = 0#8) (hx2 : rb.x2.toNat = len)
    (hbnd : dst.toNat + len ≤ 2 ^ 64)
    (hpre : P ⊢ StackBelow rb.sp cap ∗ ptsToUninit dst len ∗ Frame)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow rb.sp cap ∗
         ptsTo dst .full (List.replicate len 0#8) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine step_call26_fast (Frame := Frame) memsetUninitSpec_frameX30
    (ctx_genKp pl) hrel hven (by rw [htgt]; rfl)
    (AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide) hsp (Nat.zero_le _)
    (hpre.trans (AtomSep.sepConj_mono_right _ ?_)) (fun rb' hcs => ?_)
  · dsimp only [memsetUninitSpec]; rw [hx0, hx2]
    exact AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hbnd AtomSep.Entails.rfl)
  · dsimp only [memsetUninitSpec]; rw [hx0, hx1, hx2, csRegs_eq_of_preserved hcs]
    refine Reaches.mono_pre ?_ (hcont rb')
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_elim_left _ _))))

theorem step_kp_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {off : Nat} {r : RelocSite}
    {P Frame : SepProp} {rb : MachineRegs} {cap len : Nat}
    {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (htgt : r.target = .sym "memcpy" false := by decide)
    (hw0 : (word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64) (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hpre : P ⊢ StackBelow rb.sp cap ∗ (ptsToUninit dst len ∗ ptsTo src dq srcBs) ∗ Frame)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow rb.sp cap ∗
         ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine step_call26_fast (Frame := Frame) (memcpyUninitSpec_frameX30 dq srcBs)
    (ctx_genKp pl) hrel hven (by rw [htgt]; rfl)
    (AbiCallOk.mono_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok (onExit := onExit) dq srcBs hpl.sym_memcpy))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide) hsp (Nat.zero_le _)
    (hpre.trans (AtomSep.sepConj_mono_right _ ?_)) (fun rb' hcs => ?_)
  · dsimp only [memcpyUninitSpec]; rw [hx0, hx1, hx2]
    exact AtomSep.sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left ⟨hlen, hdst_bnd, hsrc_bnd⟩ AtomSep.Entails.rfl)
  · dsimp only [memcpyUninitSpec]; rw [hx0, hx1, csRegs_eq_of_preserved hcs]
    refine Reaches.mono_pre ?_ (hcont rb')
    have hdrop : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rb'.x0 = dst⌝) ⊢
        (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) :=
      AtomSep.sepConj_mono_right _ (AtomSep.sepConj_elim_left _ _)
    refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hdrop)))).trans ?_
    simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.rfl

/-! ## 2. `O(1)` Pair `LDP Q` / `STP Q` & Rate `ptsToUninit` Store Rules -/

theorem add_zero_64 (b : BitVec 64) : b + 0#64 = b := BitVec.add_zero b

theorem add_assoc_64 (b c1 c2 c3 : BitVec 64) (h : c1 + c2 = c3) :
    (b + c1) + c2 = b + c3 := by rw [BitVec.add_assoc, h]

theorem step_ldpQ128_twoSlots {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt1 vt2 : VReg} {base : Reg} {imm a1 a2 : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {v1 v2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn ((rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) ∗
       ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) ∗ R) post := by
  have hm : (ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2)) =
      ptsTo a1 dq (leBytes128 v1 ++ leBytes128 v2) := by
    subst ha2
    simpa [AtomSep.length_leBytes128] using
      (ptsTo_append (addr := a1) (dq := dq) (bs1 := leBytes128 v1) (bs2 := leBytes128 v2) (by simp)).symm
  rw [← AtomSep.sepConj_assoc (ptsTo a1 _ _), hm]
  refine step_atom_memRead_noReloc
    (nextPc := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
    (rb' := (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2)
    hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst ha1; rfl) (by simp) ?_ ?_
  · dsimp only [evalMemReadFinish?, AtomSep.decodeSimdSizedPure,
      AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure, SimdMemSize.bytes]
    rw [AtomSep.word128OfBytesLE_append_leBytes128_zero,
        AtomSep.word128OfBytesLE_append_leBytes128_sixteen,
        AtomSep.word128OfBytesLE_leBytes128]
  · rw [← hm, AtomSep.sepConj_assoc (ptsTo a1 _ _)]; exact hcont

theorem step_stpQ128_twoSlots {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt1 vt2 : VReg} {base : Reg} {imm a1 a2 : BitVec 64}
    {rb : MachineRegs} {o1 o2 w1 w2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hw1 : rb.readVReg128 vt1 = w1) (hw2 : rb.readVReg128 vt2 = w2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 w1) ∗ ptsTo a2 .full (leBytes128 w2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 o1) ∗ ptsTo a2 .full (leBytes128 o2) ∗ R) post := by
  have hm_old : (ptsTo a1 .full (leBytes128 o1) ∗ ptsTo a2 .full (leBytes128 o2)) =
      ptsTo a1 .full (leBytes128 o1 ++ leBytes128 o2) := by
    subst ha2
    simpa [AtomSep.length_leBytes128] using
      (ptsTo_append (addr := a1) (dq := .full) (bs1 := leBytes128 o1) (bs2 := leBytes128 o2) (by simp)).symm
  have hm_new : (ptsTo a1 .full (leBytes128 w1) ∗ ptsTo a2 .full (leBytes128 w2)) =
      ptsTo a1 .full (leBytes128 w1 ++ leBytes128 w2) := by
    subst ha2
    simpa [AtomSep.length_leBytes128] using
      (ptsTo_append (addr := a1) (dq := .full) (bs1 := leBytes128 w1) (bs2 := leBytes128 w2) (by simp)).symm
  rw [← AtomSep.sepConj_assoc (ptsTo a1 _ _), hm_old]
  refine step_atom_memWrite_ptsTo_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst ha1 hw1 hw2; rfl) (by simp) ?_
  dsimp only [AtomSep.applyAddrWritebackPure, AtomSep.encodeSimdSizedPure]
  rw [hw1, hw2, ← hm_new, AtomSep.sepConj_assoc (ptsTo a1 _ _)]; exact hcont

theorem step_stpQ128_twoUninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt1 vt2 : VReg} {base : Reg} {imm a1 a2 : BitVec 64}
    {rb : MachineRegs} {w1 w2 : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hsp : checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = a1) (ha2 : a1 + 16#64 = a2)
    (hw1 : rb.readVReg128 vt1 = w1) (hw2 : rb.readVReg128 vt2 = w2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo a1 .full (leBytes128 w1) ∗ ptsTo a2 .full (leBytes128 w2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit a1 16 ∗ ptsToUninit a2 16 ∗ R) post := by
  have hm_u : (ptsToUninit a1 16 ∗ ptsToUninit a2 16) = ptsToUninit a1 32 := by
    subst ha2; exact (AtomSep.ptsToUninit_add (m := 16) (n := 16) (by decide)).symm
  have hm_new : (ptsTo a1 .full (leBytes128 w1) ∗ ptsTo a2 .full (leBytes128 w2)) =
      ptsTo a1 .full (leBytes128 w1 ++ leBytes128 w2) := by
    subst ha2
    simpa [AtomSep.length_leBytes128] using
      (ptsTo_append (addr := a1) (dq := .full) (bs1 := leBytes128 w1) (bs2 := leBytes128 w2) (by simp)).symm
  rw [← AtomSep.sepConj_assoc (ptsToUninit a1 16), hm_u]
  refine step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst ha1 hw1 hw2; rfl) rfl (by simp) ?_
  dsimp only [AtomSep.applyAddrWritebackPure, AtomSep.encodeSimdSizedPure]
  rw [hw1, hw2, ← hm_new, AtomSep.sepConj_assoc (ptsTo a1 _ _)]; exact hcont

theorem step_strQ128_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {val : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .Q128 vt (.Offset base imm)))
    (hsp : checkMemSPAligned (.strSimd .Q128 vt (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = addr) (hval : rb.readVReg128 vt = val)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes128 val) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr 16 ∗ R) post :=
  step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (evalMemWrite_strQ128_addr _ vt base imm addr rb val haddr hval) rfl (by simp) hcont

theorem step_sturQ128_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {val : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .Q128 vt (.UnscaledOffset base imm)))
    (hsp : checkMemSPAligned (.strSimd .Q128 vt (.UnscaledOffset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = addr) (hval : rb.readVReg128 vt = val)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes128 val) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr 16 ∗ R) post :=
  step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst haddr hval; rfl) rfl (by simp) hcont

theorem step_strD64_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {vt : VReg} {base : Reg} {imm addr : BitVec 64}
    {rb : MachineRegs} {val : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.strSimd .D64 vt (.Offset base imm)))
    (hsp : checkMemSPAligned (.strSimd .D64 vt (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = addr) (hval : rb.readVReg128 vt = val)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes64 (val.truncate 64)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr 8 ∗ R) post :=
  step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst haddr hval; rfl) rfl (by simp) hcont

theorem step_strX64_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rt base : Reg} {imm addr val : BitVec 64}
    {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.str .X64 rt (.Offset base imm)))
    (hsp : checkMemSPAligned (.str .X64 rt (.Offset base imm)) rb = true)
    (haddr : rb.readReg64 base + imm = addr) (hval : rb.readReg64 rt = val)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes64 val) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr 8 ∗ R) post :=
  step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp
    (by subst haddr hval; rfl) rfl (by simp) hcont

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
