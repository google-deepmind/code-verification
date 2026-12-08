/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms

/-!
# Shared `kyber_generate_keypair` Sub-Atom, Stack, & Call Combinators (`KyberKeyGenCallBase`)

Consolidates the duplicated region-slice, stack-bound, `ptsTo`/`ptsToUninit` split-merge,
`subAtom` enter/exit, and `memset`/`memcpy`/`keccak2` call-dispatch lemmas shared across
`KyberKeyGenNoiseEKeccak`, `KyberKeyGenPack`, and `KyberKeyGenEncode` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepConj_elim_right bupd_frame_r
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok
  memcpyUninitSpec memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open CryptoGames.SHA3 (sha3_256List shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink step_call26_fast reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_136_06SingleSpec keccak2_136_06SingleSpec_frameX30
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memset ctx_memcpy ctx_keccak
)

/-! ## 1. Region Slicing & Stack Helpers -/

theorem kgNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel

theorem kg_drop_take_of_region {reg : List (BitVec 8)} {base regLen rel len : Nat}
    (hreg : reg = (kyberKeyGenNeonAtom.bytes.drop base).take regLen)
    (h : rel + len ≤ regLen := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (base + rel)).take len = (reg.drop rel).take len := by
  rw [hreg, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem kg_call_bl_of_region {reg : List (BitVec 8)} {base regLen off : Nat}
    (hreg : reg = (kyberKeyGenNeonAtom.bytes.drop base).take regLen)
    (hoff : base ≤ off := by decide)
    (hr : (off - base) + 4 ≤ regLen := by decide)
    (hw : word32OfBytesLE reg (off - base) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have hget : ∀ k, k < regLen → kyberKeyGenNeonAtom.bytes.getD (base + k) 0#8 = reg.getD k 0#8 := fun k hk => by
    rw [hreg]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
  have hoff_eq : off = base + (off - base) := by omega
  rw [hoff_eq]
  unfold word32OfBytesLE at hw ⊢
  simp only [Nat.add_assoc, hget (off - base) (by omega), hget (off - base + 1) (by omega),
    hget (off - base + 2) (by omega), hget (off - base + 3) (by omega)]
  exact hw

theorem kg_sp_off_len_bound {sp : BitVec 64} {bound : Nat} (hbnd : sp.toNat + bound ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ bound ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]
  omega

theorem kg_uninit_split_at (ptr : BitVec 64) (off m n : Nat)
    (hbnd : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (ptr + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (ptr + BitVec.ofNat 64 off) m ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (off + m)) n) := by
  rw [ptsToUninit_add hbnd, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem kg_ptsTo_merge_at {ptr : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)} (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo (ptr + BitVec.ofNat 64 off) dq bs1 ∗
     ptsTo (ptr + BitVec.ofNat 64 (off + bs1.length)) dq bs2) =
    ptsTo (ptr + BitVec.ofNat 64 off) dq (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := ptr + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := bs1) (bs2 := bs2) hbnd).symm
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

theorem kg_ptsTo_split32_16_16 (sp : BitVec 64) (off : Nat) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) .full bs =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (bs.take 16) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (bs.drop 16)) := by
  have h16 : (bs.take 16).length = 16 := by simp [hbs]
  have h := kg_ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hbs])
  rw [h16, List.take_append_drop] at h; exact h.symm

theorem kg_keccak_desc_merge (sp : BitVec 64) (off : Nat)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 (BitVec.ofNat 64 len0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 (BitVec.ofNat 64 len1))) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 len0 p1 len1) := by
  dsimp only [keccakSlicePairBytes]
  have h1 := kg_ptsTo_merge_at (ptr := sp) (off := off + 16) (dq := .full)
    (bs1 := leBytes64 p1) (bs2 := leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [AtomSep.Pure.leBytes64_length, show off + 16 + 8 = off + 24 by omega] at h1
  have h2 := kg_ptsTo_merge_at (ptr := sp) (off := off + 8) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 len0))
    (bs2 := leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [AtomSep.Pure.leBytes64_length, show off + 8 + 8 = off + 16 by omega] at h2
  have h3 := kg_ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := leBytes64 p0)
    (bs2 := leBytes64 (BitVec.ofNat 64 len0) ++ (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1))) (by simp)
  simp only [AtomSep.Pure.leBytes64_length] at h3
  rw [h1, h2, h3]; simp only [List.append_assoc]

/-! ## 2. Sub-Atom & Call Dispatch Combinators -/

theorem reaches_with_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post) :
    Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine Reaches.dupl_pers ?_
  rw [show (KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) =
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) by sep_perm]
  exact Reaches.mono_pre (sepConj_mono_left _ (ctx_kyberKeyGenNeon pl)) h

theorem reaches_drop_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) :=
      by sep_frame) :
    Reaches onExit pc Q post :=
  Reaches.mono_pre (hperm.trans (sepConj_elim_right _ _)) h

theorem reaches_enter_kg_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hbs : bs = (kyberKeyGenNeonAtom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink kyberKeyGenNeonAtom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ 29396 := by decide +kernel)
    (hrel : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ P) post :=
  reaches_enter_named_subAtom sub hsub kgNeonAtom_len hbs hbody
    hlen4 hstart4 (by decide +kernel) hbnd hrel

theorem reaches_exit_kg_subAtom {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink kyberKeyGenNeonAtom pl start pl')
    (hcont : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ P') post)
    (hend : start + stopOff = endOff := by decide)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P' := by sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  exact reaches_exit_named_subAtom sub hsub hlink hend hcont rfl

theorem step_kg_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst : BitVec 64} {len off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1.truncate 8 = 0#8) (hx2 : rb.x2.toNat = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.symAddr "memset") (KyberKeyGenLoadedCtx pl) memsetUninitSpec :=
    AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ memsetUninitSpec.pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memsetUninitSpec]; rw [hsp_rb, hx0, hx2]; sep_frame
  · refine step_call26_fast memsetUninitSpec_frameX30 (ctx_kyberKeyGenNeon pl)
      hrel hven rfl hok rfl rfl rfl hw (by decide)
      (hsp_rb ▸ hsp16) (Nat.zero_le _) Entails.rfl fun rb' hcs => ?_
    dsimp only [memsetUninitSpec]; rw [hsp_rb, hx0, hx1, hx2]
    exact Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Frame))
      (by sep_frame) (Reaches.pure_left fun _ => hcont rb' hcs)

theorem step_kg_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst src : BitVec 64} {len : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8)) {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64) (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.symAddr "memcpy") (KyberKeyGenLoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
    AbiCallOk.mono_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ (memcpyUninitSpec dq srcBs).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memcpyUninitSpec]; rw [hsp_rb, hx0, hx1, hx2]
    have hpure : srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64 :=
      ⟨hlen, hdst_bnd, hsrc_bnd⟩
    sep_frame
  · refine step_call26_fast (memcpyUninitSpec_frameX30 dq srcBs) (ctx_kyberKeyGenNeon pl)
      hrel hven rfl hok rfl rfl rfl hw (by decide)
      (hsp_rb ▸ hsp16) (Nat.zero_le _) Entails.rfl fun rb' hcs => ?_
    dsimp only [memcpyUninitSpec]; rw [hsp_rb, hx0, hx1]
    exact Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame))
      (by sep_frame) (Reaches.pure_left fun _ => hcont rb' hcs)

theorem step_kg_keccak2_1f {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr p0 p1 out1 out2 : BitVec 64}
    (msg0 msg1 : List (BitVec 8)) {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hcap : 1136 ≤ cap)
    (hlen0 : msg0.length = 33) (hlen1 : msg1.length = 33)
    (hp0_bnd : p0.toNat + 33 ≤ 2 ^ 64) (hp1_bnd : p1.toNat + 33 ≤ 2 ^ 64)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = 128#64)
    (hx3 : rb.x3 = out2) (hx4 : rb.x4 = 128#64)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
         ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
         ptsTo out1 .full (shake256List 128 msg0) ∗
         ptsTo out2 .full (shake256List 128 msg1) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
        ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
        ptsToUninit out1 128 ∗ ptsToUninit out2 128 ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id)
      (KyberKeyGenLoadedCtx pl) (keccak2_136_1fSpec 128 .full .full .full p0 p1 msg0 msg1) :=
    AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_ok onExit 128 .full .full .full p0 p1 msg0 msg1)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗
       (keccak2_136_1fSpec 128 .full .full .full p0 p1 msg0 msg1).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [keccak2_136_1fSpec]; rw [hsp_rb, hx0, hx1, hx2, hx3, hx4, hlen0, hlen1]
    have hpure : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
        (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧ 33 = 33 ∧ 33 < 2 ^ 32 ∧
        p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 :=
      ⟨Or.inr rfl, rfl, rfl, rfl, by decide, hp0_bnd, hp1_bnd⟩
    sep_frame
  · refine step_call26_fast (keccak2_136_1fSpec_frameX30 128 .full .full .full p0 p1 msg0 msg1)
      (ctx_kyberKeyGenNeon pl) hrel hven (by simp [LinkPlacement.targetBase]) hok
      rfl rfl rfl hw (by decide) (hsp_rb ▸ hsp16) hcap Entails.rfl fun rb' hcs => ?_
    dsimp only [keccak2_136_1fSpec]; rw [hsp_rb, hx0, hx1, hx3, hlen0, hlen1]
    exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

theorem step_kg_keccak2_06_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr msgPtr out1 out2 : BitVec 64}
    (dqDesc dqMsg : Dfrac) (msg : List (BitVec 8)) {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hcap : 1040 ≤ cap)
    (hlen_lt : msg.length < 2 ^ 32) (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = out2)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 } :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
         ptsTo msgPtr dqMsg msg ∗
         ptsTo out1 .full (sha3_256List msg) ∗
         ptsTo out2 .full (sha3_256List msg) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dqMsg msg ∗
        ptsToUninit out1 32 ∗ ptsToUninit out2 32 ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id)
      (KyberKeyGenLoadedCtx pl) (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg) :=
    AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_136_06_single_ok onExit dqDesc dqMsg msgPtr msg)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [keccak2_136_06SingleSpec]; rw [hsp_rb, hx0, hx1, hx2]
    have hpure : msg.length < 2 ^ 32 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 := ⟨hlen_lt, hmsg_bnd⟩
    sep_frame
  · refine step_call26_fast (keccak2_136_06SingleSpec_frameX30 dqDesc dqMsg msgPtr msg)
      (ctx_kyberKeyGenNeon pl) hrel hven (by simp [LinkPlacement.targetBase]) hok
      rfl rfl rfl hw (by decide) (hsp_rb ▸ hsp16) hcap Entails.rfl fun rb' hcs => ?_
    dsimp only [keccak2_136_06SingleSpec]; rw [hsp_rb, hx0, hx1, hx2]
    exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase
