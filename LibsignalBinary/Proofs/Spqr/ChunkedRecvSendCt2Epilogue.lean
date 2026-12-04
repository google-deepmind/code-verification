/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Epilogue Phase (`+0x36c..+0x3ec`)

Proves the output-assembly, deallocation, stack-frame teardown, and return epilogue
(`+0x36c..+0x3ec`) of `Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) plus shared
separation-logic framing helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left
  word128OfBytesLE_append_leBytes128_sixteen
)
open Carbon.Pure (word128OfBytesLE_leBytes128 leBytes128_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator MlKem spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.RelocOwn (ptsTo_128_split)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff ct1SentEkRecvSendCt2Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SendCt2OutOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve (
  ptsToU64_pair_eq_128 reaches_forget_ptsTo reaches_forget_u64
  reaches_forget_buf_to_uninit reaches_collapse_selfPtr_128 assemble_sendCt2OutOwn
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_sixteen

/-! ## 1. Shared Framing & Offset Helpers -/

theorem bind_ptr {P : Prop} {p : BitVec 64} (_hne : p ≠ 0#64)
    (hk : ∀ q : BitVec 64, q = p → P) : P :=
  hk p rfl

theorem add_off (p a b c : BitVec 64) (h : a + b = c) : (p + a) + b = p + c := by
  rw [BitVec.add_assoc, h]

theorem ptsTo_pair64_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  rw [ptsTo_append (by
    have ha : (leBytes64 a).length = 8 := rfl
    have hb : (leBytes64 b).length = 8 := rfl
    omega)]
  rfl

theorem ptsTo_pair64_off_eq (p off off8 : BitVec 64) (h : off + 8#64 = off8)
    (a b : BitVec 64) :
    ptsTo (p + off) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + off8) .full b) := by
  rw [ptsTo_pair64_eq, BitVec.add_assoc, h]

theorem ptsToU64_pair_off_eq (p off off8 : BitVec 64) (h : off + 8#64 = off8)
    (a b : BitVec 64) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + off8) .full b) =
      ptsTo (p + off) .full (leBytes128 (b ++ a)) := by
  rw [← h, ← BitVec.add_assoc, ptsToU64_pair_eq_128]

theorem ptsTo_pair128_eq (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 0x10#64) .full (leBytes128 b)) := by
  rw [ptsTo_append (by simp [leBytes128_length]), leBytes128_length]

theorem ptsTo_128_join_from_stp4 (base : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 128) :
    (ptsTo base .full
        (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (base + 0x20#64) .full
        (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
     ptsTo (base + 0x40#64) .full
        (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
     ptsTo (base + 0x60#64) .full
        (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))) ⊢
    ptsTo base .full bs := by
  rw [ptsTo_pair128_eq base, ptsTo_pair128_eq (base + 0x20#64),
      ptsTo_pair128_eq (base + 0x40#64), ptsTo_pair128_eq (base + 0x60#64)]
  simp only [BitVec.add_assoc]
  rw [ptsTo_128_split base hlen]
  sep_perm

theorem reaches_forget_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P rest : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo addr .full bs ∗ rest)
    (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ rest) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  simpa only [Carbon.emp_sepConj] using
    reaches_forget_ptsTo (A := emp) (B := emp) addr len hlen
      (by simpa only [Carbon.emp_sepConj] using hk)

theorem reaches_forget_u64_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P rest : SepProp} (addr val : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToU64 addr .full val ∗ rest)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ rest) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  simpa only [Carbon.emp_sepConj] using
    reaches_forget_u64 (A := emp) (B := emp) addr val
      (by simpa only [Carbon.emp_sepConj] using hk)

theorem reaches_forget_buf_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P rest : SepProp} (ptr : BitVec 64) {bs : List (BitVec 8)} (cap : Nat)
    {post : BitVec 64 → SepProp}
    (hp : P ⊢ (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ rest)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hk : Reaches onExit pc (ptsToUninit ptr cap ∗ rest) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  simpa only [Carbon.emp_sepConj] using
    reaches_forget_buf_to_uninit (A := emp) (B := emp) ptr cap hle hcap
      (by simpa only [Carbon.emp_sepConj] using hk)

theorem uninit_104_out (p : BitVec 64) :
    ptsToUninit p 0x68 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 8) := by
  rw [show (0x68 : Nat) = 32 + 72 from rfl, ptsToUninit_add (by decide),
      show (72 : Nat) = 16 + 56 from rfl, ptsToUninit_add (by decide),
      show (56 : Nat) = 16 + 40 from rfl, ptsToUninit_add (by decide),
      show (40 : Nat) = 16 + 24 from rfl, ptsToUninit_add (by decide),
      show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem uninit_128_as_4x32 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗
       ptsToUninit (p + 0x40#64) 32 ∗ ptsToUninit (p + 0x60#64) 32) := by
  rw [show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide),
      show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide),
      show ptsToUninit (p + 32#64 + 32#64) 64 =
        ptsToUninit (p + 32#64 + 32#64) (32 + 32) from rfl,
      ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem uninit_frame_0x150 (p : BitVec 64) :
    ptsToUninit p 0x150 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 0x08#64) 16 ∗ ptsToUninit (p + 0x18#64) 8 ∗
       ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 8 ∗ ptsToUninit (p + 0x38#64) 8 ∗
       ptsToUninit (p + 0x40#64) 8 ∗ ptsToUninit (p + 0x48#64) 168 ∗
       ptsToUninit (p + 0xf0#64) 16 ∗ ptsToUninit (p + 0x100#64) 16 ∗
       ptsToUninit (p + 0x110#64) 16 ∗ ptsToUninit (p + 0x120#64) 16 ∗
       ptsToUninit (p + 0x130#64) 16 ∗ ptsToUninit (p + 0x140#64) 16) := by
  rw [show (0x150 : Nat) = 8 + 328 from rfl, ptsToUninit_add (by decide),
      show (328 : Nat) = 16 + 312 from rfl, ptsToUninit_add (by decide),
      show (312 : Nat) = 8 + 304 from rfl, ptsToUninit_add (by decide),
      show (304 : Nat) = 16 + 288 from rfl, ptsToUninit_add (by decide),
      show (288 : Nat) = 8 + 280 from rfl, ptsToUninit_add (by decide),
      show (280 : Nat) = 8 + 272 from rfl, ptsToUninit_add (by decide),
      show (272 : Nat) = 8 + 264 from rfl, ptsToUninit_add (by decide),
      show (264 : Nat) = 168 + 96 from rfl, ptsToUninit_add (by decide),
      show (96 : Nat) = 16 + 80 from rfl, ptsToUninit_add (by decide),
      show (80 : Nat) = 16 + 64 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  have h64 : ∀ q : BitVec 64, ptsToUninit q 64 =
      (ptsToUninit q 16 ∗ ptsToUninit (q + 0x10#64) 16 ∗
       ptsToUninit (q + 0x20#64) 16 ∗ ptsToUninit (q + 0x30#64) 16) := by
    intro q
    rw [show ptsToUninit q 64 = ptsToUninit q (16 + 48) from rfl, ptsToUninit_add (by decide),
        show (48 : Nat) = 16 + 32 from rfl, ptsToUninit_add (by decide),
        show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  rw [h64]
  simp only [BitVec.add_assoc]
  rfl

theorem cs_simd_chain4 {rb a1 a2 b2 a3 b3 a4 b4 r t : MachineRegs}
    {v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 vsp : BitVec 64}
    (hr : r = t)
    (h1 : CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := v21, x22 := v22, x23 := v23, x24 := v24,
        x25 := v25, x26 := v26, x27 := v27, x28 := v28, x29 := v29, sp := vsp } a1)
    (h2 : CalleeSavedPreserved a2 b2)
    (h3 : CalleeSavedPreserved a3 b3)
    (h4 : CalleeSavedPreserved a4 b4)
    (hd12 : a2.simd = a1.simd) (hd23 : a3.simd = b2.simd) (hd34 : a4.simd = b3.simd)
    (hdt : t.simd.v8 = b4.simd.v8 ∧ t.simd.v9 = b4.simd.v9 ∧ t.simd.v10 = b4.simd.v10 ∧
      t.simd.v11 = b4.simd.v11 ∧ t.simd.v12 = b4.simd.v12 ∧ t.simd.v13 = b4.simd.v13 ∧
      t.simd.v14 = b4.simd.v14 ∧ t.simd.v15 = b4.simd.v15)
    (hgpr : CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := t.x21, x22 := t.x22,
        x23 := v23, x24 := v24, x25 := v25, x26 := v26,
        x27 := t.x27, x28 := t.x28, x29 := v29, sp := vsp }
      { t with simd := rb.simd }) :
    CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := r.x21, x22 := r.x22,
        x23 := v23, x24 := v24, x25 := v25, x26 := v26,
        x27 := r.x27, x28 := r.x28, x29 := v29, sp := vsp } r := by
  rcases hdt with ⟨tv8, tv9, tv10, tv11, tv12, tv13, tv14, tv15⟩
  have hs : r.simd = t.simd := congrArg MachineRegs.simd hr
  have c : ∀ (f : Carbon.SimdRegs → BitVec 128),
      (f b4.simd).truncate 64 = (f a4.simd).truncate 64 →
      (f b3.simd).truncate 64 = (f a3.simd).truncate 64 →
      (f b2.simd).truncate 64 = (f a2.simd).truncate 64 →
      (f a1.simd).truncate 64 = (f rb.simd).truncate 64 →
      f t.simd = f b4.simd →
      (f r.simd).truncate 64 = (f rb.simd).truncate 64 := by
    intro f e4 e3 e2 e1 et
    rw [hs, et, e4, hd34, e3, hd23, e2, hd12, e1]
  exact ⟨(congrArg MachineRegs.x19 hr).trans hgpr.x19_eq,
    (congrArg MachineRegs.x20 hr).trans hgpr.x20_eq,
    rfl, rfl,
    (congrArg MachineRegs.x23 hr).trans hgpr.x23_eq,
    (congrArg MachineRegs.x24 hr).trans hgpr.x24_eq,
    (congrArg MachineRegs.x25 hr).trans hgpr.x25_eq,
    (congrArg MachineRegs.x26 hr).trans hgpr.x26_eq,
    rfl, rfl,
    (congrArg MachineRegs.x29 hr).trans hgpr.x29_eq,
    (congrArg MachineRegs.sp hr).trans hgpr.sp_eq,
    c (·.v8) h4.d8_eq h3.d8_eq h2.d8_eq h1.d8_eq tv8,
    c (·.v9) h4.d9_eq h3.d9_eq h2.d9_eq h1.d9_eq tv9,
    c (·.v10) h4.d10_eq h3.d10_eq h2.d10_eq h1.d10_eq tv10,
    c (·.v11) h4.d11_eq h3.d11_eq h2.d11_eq h1.d11_eq tv11,
    c (·.v12) h4.d12_eq h3.d12_eq h2.d12_eq h1.d12_eq tv12,
    c (·.v13) h4.d13_eq h3.d13_eq h2.d13_eq h1.d13_eq tv13,
    c (·.v14) h4.d14_eq h3.d14_eq h2.d14_eq h1.d14_eq tv14,
    c (·.v15) h4.d15_eq h3.d15_eq h2.d15_eq h1.d15_eq tv15⟩

theorem cs_patch_p5c {rb r t : MachineRegs}
    {v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 vsp : BitVec 64}
    (hr : r = t)
    (hgpr : CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := v21, x22 := v22,
        x23 := v23, x24 := v24, x25 := v25, x26 := v26,
        x27 := v27, x28 := v28, x29 := v29, sp := vsp }
      { t with x21 := v21, x22 := v22, x27 := v27, simd := rb.simd })
    (hd : t.simd.v8 = rb.simd.v8 ∧ t.simd.v9 = rb.simd.v9 ∧
      t.simd.v10 = rb.simd.v10 ∧ t.simd.v11 = rb.simd.v11 ∧
      t.simd.v12 = rb.simd.v12 ∧ t.simd.v13 = rb.simd.v13 ∧
      t.simd.v14 = rb.simd.v14 ∧ t.simd.v15 = rb.simd.v15) :
    CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := v21, x22 := v22,
        x23 := v23, x24 := v24, x25 := v25, x26 := v26,
        x27 := v27, x28 := v28, x29 := v29, sp := vsp }
      { r with x21 := v21, x22 := v22, x27 := v27 } := by
  rcases hd with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hs := congrArg MachineRegs.simd hr
  exact ⟨(congrArg MachineRegs.x19 hr).trans hgpr.x19_eq,
    (congrArg MachineRegs.x20 hr).trans hgpr.x20_eq,
    rfl, rfl,
    (congrArg MachineRegs.x23 hr).trans hgpr.x23_eq,
    (congrArg MachineRegs.x24 hr).trans hgpr.x24_eq,
    (congrArg MachineRegs.x25 hr).trans hgpr.x25_eq,
    (congrArg MachineRegs.x26 hr).trans hgpr.x26_eq,
    rfl,
    (congrArg MachineRegs.x28 hr).trans hgpr.x28_eq,
    (congrArg MachineRegs.x29 hr).trans hgpr.x29_eq,
    (congrArg MachineRegs.sp hr).trans hgpr.sp_eq,
    congrArg (BitVec.truncate 64) ((congrArg (·.v8) hs).trans d8),
    congrArg (BitVec.truncate 64) ((congrArg (·.v9) hs).trans d9),
    congrArg (BitVec.truncate 64) ((congrArg (·.v10) hs).trans d10),
    congrArg (BitVec.truncate 64) ((congrArg (·.v11) hs).trans d11),
    congrArg (BitVec.truncate 64) ((congrArg (·.v12) hs).trans d12),
    congrArg (BitVec.truncate 64) ((congrArg (·.v13) hs).trans d13),
    congrArg (BitVec.truncate 64) ((congrArg (·.v14) hs).trans d14),
    congrArg (BitVec.truncate 64) ((congrArg (·.v15) hs).trans d15)⟩

private theorem regs_epilogue_init_eq (r : MachineRegs)
    (v19 v20 v22 v23 v24 v25 v26 v28 v29 vsp : BitVec 64)
    (h19 : r.x19 = v19) (h20 : r.x20 = v20) (h22 : r.x22 = v22)
    (h23 : r.x23 = v23) (h24 : r.x24 = v24) (h25 : r.x25 = v25) (h26 : r.x26 = v26)
    (h28 : r.x28 = v28) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
      x19 := v19, x20 := v20, x22 := v22, x23 := v23, x24 := v24,
      x25 := v25, x26 := v26, x28 := v28, x29 := v29, sp := vsp } := by
  cases r
  dsimp only at h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp
  subst h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp
  rfl

/-! ## 2. Epilogue Theorem (`+0x36c..+0x3ec`) -/

set_option maxHeartbeats 400000 in
/-- Executes `+0x36c..+0x3ec`: writes `SendCt2OutOwn` at `outPtr`, frees `ct1`, `es`, and `ek`,
restores callee-saved GPRs, frees the `0x150`-byte stack frame, and returns. -/
theorem send_ct2_epilogue_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (fp outPtr selfPtr : BitVec 64)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (ct2 mac : List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64)
    (pa sa physAfter slotsAfter physNeed slotsNeed stackRest : Nat)
    (rkCap : Nat) (rkPtr : BitVec 64) (mkCap : Nat) (mkPtr : BitVec 64)
    (esCap : Nat) (esPtr : BitVec 64) (ekCap : Nat) (ekPtr : BitVec 64)
    (ct1CapOrig : Nat) (ct1PtrOrig : BitVec 64)
    (ct1Cap' : Nat) (ct1Ptr' ct2Ptr : BitVec 64)
    (macCap : Nat) (macPtr : BitVec 64)
    (w58 w60 w68 wc0 wc8 wd0 : BitVec 64)
    (rb0 rb4 : MachineRegs)
    (hfp_eq : fp = rb0.sp - 0x150#64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_frame : 0x150 ≤ rb0.sp.toNat)
    (hfp_align : fp.toNat % 16 = 0)
    (hstack_dealloc : deps.deallocSN ≤ stackRest)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_lt : rkCap < 2 ^ 63)
    (hrk_nz : rkPtr ≠ 0#64) (hrk_bnd : rkPtr.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_lt : mkCap < 2 ^ 63)
    (hmk_nz : mkPtr ≠ 0#64) (hmk_bnd : mkPtr.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : 2080 ≤ esCap) (hes_lt : esCap < 2 ^ 63)
    (hes_nz : esPtr ≠ 0#64) (_hes_bnd : esPtr.toNat + esCap ≤ 2 ^ 64)
    (hek_le : 1152 ≤ ekCap) (hek_lt : ekCap < 2 ^ 63)
    (hek_nz : ekPtr ≠ 0#64) (_hek_bnd : ekPtr.toNat + ekCap ≤ 2 ^ 64)
    (hes_len : self.es.length = 2080) (hek_len : self.ek.length = 1152)
    (hct2_len : ct2.length = 128) (hct2_nz : ct2Ptr ≠ 0#64) (hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64)
    (hct1_cap_ge : self.ct1.length + 128 ≤ ct1Cap') (hct1_cap_lt : ct1Cap' < 2 ^ 63)
    (hct1_nz' : ct1Ptr' ≠ 0#64) (_hct1_bnd' : ct1Ptr'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ macCap) (hmac_lt : macCap < 2 ^ 63)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64)
    (hres_eq : res = (({ epoch := self.epoch, auth := self.auth } : Ct2Sent (spqrAuthApi F)), ct2, mac))
    (hpa_fin : pa - physNeed ≤ physAfter) (hsa_fin : sa - slotsNeed ≤ slotsAfter)
    (hcs4_d : CalleeSavedPreserved
      { rb0 with
        x19 := rb4.x19, x20 := rb4.x20, x21 := rb4.x21, x22 := rb4.x22,
        x23 := rb4.x23, x24 := rb4.x24, x25 := rb4.x25, x26 := rb4.x26,
        x27 := rb4.x27, x28 := rb4.x28, x29 := rb4.x29, sp := rb4.sp } rb4)
    (hx19 : rb4.x19 = esPtr) (hx20 : rb4.x20 = ekPtr) (hx22 : rb4.x22 = ct1Ptr')
    (hx23 : rb4.x23 = outPtr) (hx24 : rb4.x24 = selfPtr)
    (hx25 : rb4.x25 = mkPtr) (hx26 : rb4.x26 = BitVec.ofNat 64 self.auth.macKey.length)
    (hx28 : rb4.x28 = ct2Ptr) (hx29 : rb4.x29 = fp + 0xf0#64) (hsp4 : rb4.sp = fp) :
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x36c#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow fp stackRest ∗ m.Heap physAfter slotsAfter ∗
        ptsTo ct1Ptr' .full (self.ct1 ++ ct2) ∗
        ptsToUninit (ct1Ptr' + BitVec.ofNat 64 (self.ct1 ++ ct2).length)
          (ct1Cap' - (self.ct1 ++ ct2).length) ∗
        m.Block ct1Ptr' ct1Cap' ∗
        ptsTo esPtr .full self.es ∗ ptsToUninit (esPtr + 2080#64) (esCap - 2080) ∗ m.Block esPtr esCap ∗
        ptsTo ekPtr .full self.ek ∗ ptsToUninit (ekPtr + 1152#64) (ekCap - 1152) ∗ m.Block ekPtr ekCap ∗
        ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
        (if macCap = 0 then emp
         else ptsTo macPtr .full mac ∗
           (if (.full : Dfrac) = .full then
             ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) (macCap - mac.length) ∗ m.Block macPtr macCap
            else emp)) ∗
        (if rkCap = 0 then emp
         else ptsTo rkPtr .full self.auth.rootKey ∗
           (if (.full : Dfrac) = .full then
             ptsToUninit (rkPtr + BitVec.ofNat 64 self.auth.rootKey.length)
               (rkCap - self.auth.rootKey.length) ∗ m.Block rkPtr rkCap
            else emp)) ∗
        ptsTo mkPtr .full self.auth.macKey ∗
        (if mkCap = 0 then emp
         else ptsToUninit (mkPtr + BitVec.ofNat 64 self.auth.macKey.length)
             (mkCap - self.auth.macKey.length) ∗ m.Block mkPtr mkCap) ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
        ptsToUninit fp 8 ∗ ptsToU64 (fp + 0x08#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (fp + 0x10#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (fp + 0x18#64) .full self.epoch ∗
        ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap') ∗
        ptsToU64 (fp + 0x28#64) .full ct1Ptr' ∗
        ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsToUninit (fp + 0x38#64) 8 ∗
        ptsTo (fp + 0x40#64) .full (leBytes128 (macPtr ++ BitVec.ofNat 64 macCap)) ∗
        ptsToU64 (fp + 0x50#64) .full (BitVec.ofNat 64 mac.length) ∗
        ptsToU64 (fp + 0x58#64) .full w58 ∗ ptsToU64 (fp + 0x60#64) .full w60 ∗
        ptsToU64 (fp + 0x68#64) .full w68 ∗ ptsToUninit (fp + 0x70#64) 80 ∗
        ptsToU64 (fp + 0xc0#64) .full wc0 ∗ ptsToU64 (fp + 0xc8#64) .full wc8 ∗
        ptsToU64 (fp + 0xd0#64) .full wd0 ∗
        ptsTo (fp + 0xd8#64) .full (toBEBytes 8 self.epoch) ∗
        ptsToUninit (fp + 0xe0#64) 16 ∗
        ptsToU64 (fp + 0xf0#64) .full rb0.x29 ∗ ptsToU64 (fp + 0xf8#64) .full rb0.x30 ∗
        ptsToU64 (fp + 0x100#64) .full rb0.x28 ∗ ptsToU64 (fp + 0x108#64) .full rb0.x27 ∗
        ptsToU64 (fp + 0x110#64) .full rb0.x26 ∗ ptsToU64 (fp + 0x118#64) .full rb0.x25 ∗
        ptsToU64 (fp + 0x120#64) .full rb0.x24 ∗ ptsToU64 (fp + 0x128#64) .full rb0.x23 ∗
        ptsToU64 (fp + 0x130#64) .full rb0.x22 ∗ ptsToU64 (fp + 0x138#64) .full rb0.x21 ∗
        ptsToU64 (fp + 0x140#64) .full rb0.x20 ∗ ptsToU64 (fp + 0x148#64) .full rb0.x19 ∗
        ptsToUninit outPtr 32 ∗ ptsToUninit (outPtr + 0x20#64) 16 ∗
        ptsToUninit (outPtr + 0x30#64) 16 ∗ ptsToUninit (outPtr + 0x40#64) 16 ∗
        ptsToUninit (outPtr + 0x50#64) 16 ∗ ptsToUninit (outPtr + 0x60#64) 8 ∗
        ptsTo selfPtr .full (leBytes128 (rkPtr ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (selfPtr + 0x10#64) .full
          (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsToU64 (selfPtr + 0x20#64) .full mkPtr ∗
        ptsToU64 (selfPtr + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (selfPtr + 0x38#64) .full esPtr ∗ ptsToU64 (selfPtr + 0x40#64) .full 2080#64 ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (selfPtr + 0x50#64) .full ekPtr ∗ ptsToU64 (selfPtr + 0x58#64) .full 1152#64 ∗
        ptsTo (selfPtr + 0x60#64) .full (leBytes128 (ct1PtrOrig ++ BitVec.ofNat 64 ct1CapOrig)) ∗
        ptsToU64 (selfPtr + 0x70#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsToU64 (selfPtr + 0x78#64) .full self.epoch)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (0x150 + stackRest) ∗
          (∃ₛ paF saF : Nat,
            ⌜pa - physNeed ≤ paF ∧ sa - slotsNeed ≤ saF⌝ ∗
            SendCt2OutOwn m.Block outPtr .full res ∗
            ptsToUninit selfPtr 0x80 ∗
            m.Heap paF saF ∗
            LogFilterOff pl dqLog logVal)) := by
  have _hven3a4 := hpl.ven_send_ct2 0x3a4 (by decide)
  have _hven3b8 := hpl.ven_send_ct2 0x3b8 (by decide)
  have _hven3cc := hpl.ven_send_ct2 0x3cc (by decide)
  have hbe_ep_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  rw [regs_epilogue_init_eq rb4 esPtr ekPtr ct1Ptr' outPtr selfPtr mkPtr
    (BitVec.ofNat 64 self.auth.macKey.length) ct2Ptr (fp + 0xf0#64) fp
    hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp4]
  -- `+0x36c..+0x398`: write `SendCt2OutOwn` header fields at `outPtr`
  sym_steps
  have hct1_bv_nz : BitVec.ofNat 64 ct1Cap' ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hct1_cap_lt (by decide))] at ht
    simp at ht; omega
  sym_branch hcbz_ct1
  · exfalso; exact hct1_bv_nz (by simpa using hcbz_ct1)
  · sym_block to 0x3a4
    have hct12_le_cap : (self.ct1 ++ ct2).length ≤ ct1Cap' := by
      rw [List.length_append, hct2_len]; exact hct1_cap_ge
    refine reaches_forget_buf_at ct1Ptr' ct1Cap' (by sep_cancel; exact Entails.rfl)
      hct12_le_cap (Nat.le_of_lt (Nat.lt_trans hct1_cap_lt (by decide))) ?_
    have hcall_free_ct1 := deps.dealloc_no_refund_ok ct1Ptr' ct1Cap' physAfter slotsAfter
    sym_call hcall_free_ct1
    have hcs_free_ct1 := ‹CalleeSavedPreserved _ _›
    -- `+0x3a8..+0x3b8`: `dealloc(esPtr, esCap, 1)`
    have hes_bv_nz : BitVec.ofNat 64 esCap ≠ 0#64 := by
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hes_lt (by decide))] at ht
      simp at ht; omega
    sym_steps
    sym_branch hcbz_es
    · exfalso; exact hes_bv_nz (by simpa using hcbz_es)
    · sym_block to 0x3b8
      have hes_2080_eq : esPtr + 2080#64 = esPtr + BitVec.ofNat 64 self.es.length := by
        rw [hes_len]
      have hes_sub_eq : esCap - 2080 = esCap - self.es.length := by rw [hes_len]
      rw [hes_2080_eq, hes_sub_eq]
      refine reaches_forget_buf_at esPtr esCap (by sep_cancel; exact Entails.rfl)
        (by rw [hes_len]; exact hes_le) (Nat.le_of_lt (Nat.lt_trans hes_lt (by decide))) ?_
      have hcall_free_es := deps.dealloc_no_refund_ok esPtr esCap physAfter slotsAfter
      sym_call hcall_free_es
      have hcs_free_es := ‹CalleeSavedPreserved _ _›
      -- `+0x3bc..+0x3cc`: `dealloc(ekPtr, ekCap, 1)`
      have hek_bv_nz : BitVec.ofNat 64 ekCap ≠ 0#64 := by
        intro h0
        have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hek_lt (by decide))] at ht
        simp at ht; omega
      sym_steps
      sym_branch hcbz_ek
      · exfalso; exact hek_bv_nz (by simpa using hcbz_ek)
      · sym_block to 0x3cc
        have hek_1152_eq : ekPtr + 1152#64 = ekPtr + BitVec.ofNat 64 self.ek.length := by
          rw [hek_len]
        have hek_sub_eq : ekCap - 1152 = ekCap - self.ek.length := by rw [hek_len]
        rw [hek_1152_eq, hek_sub_eq]
        refine reaches_forget_buf_at ekPtr ekCap (by sep_cancel; exact Entails.rfl)
          (by rw [hek_len]; exact hek_le) (Nat.le_of_lt (Nat.lt_trans hek_lt (by decide))) ?_
        have hcall_free_ek := deps.dealloc_no_refund_ok ekPtr ekCap physAfter slotsAfter
        sym_call hcall_free_ek
        have hcs_free_ek := ‹CalleeSavedPreserved _ _›
        -- `+0x3d0..+0x3ec`: restore callee-saved GPRs, `add sp, sp, #0x150`, free stack, & `ret`
        sym_steps
        refine reaches_forget_at (fp + 0xd8#64) 8 (by sep_cancel; exact Entails.rfl) hbe_ep_len ?_
        refine reaches_forget_at (fp + 0x40#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        stack_frame join fp
        subst hfp_eq
        have hsp_restore : (rb0.sp - 0x150#64) + 0x150#64 = rb0.sp := by bv_omega
        rw [hsp_restore]
        sym_stack_free
        -- Collapse `selfPtr` (`0x80` B)
        refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
          (reaches_collapse_selfPtr_128 (A := ctx) (B := regsOwn _) selfPtr
            (rkPtr ++ BitVec.ofNat 64 rkCap)
            (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)
            (ct1PtrOrig ++ BitVec.ofNat 64 ct1CapOrig)
            mkPtr (BitVec.ofNat 64 self.auth.macKey.length)
            (BitVec.ofNat 64 esCap) esPtr 2080#64
            (BitVec.ofNat 64 ekCap) ekPtr 1152#64
            (BitVec.ofNat 64 self.ct1.length) self.epoch ?_)
        -- Assemble `SendCt2OutOwn` at `outPtr` BEFORE `sym_ret`
        have h128_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 := rfl
        rw [ptsTo_pair128_eq outPtr,
            ptsTo_pair64_off_eq outPtr 0x20#64 0x28#64 rfl,
            ptsTo_pair64_off_eq outPtr 0x30#64 0x38#64 rfl,
            ptsTo_pair64_off_eq outPtr 0x40#64 0x48#64 rfl,
            h128_zext]
        have hout_asm := assemble_sendCt2OutOwn (F := F) m.Block outPtr
          self.auth self.epoch ct2 mac
          rkCap rkPtr mkCap mkPtr ct2Ptr macCap macPtr
          hout_bnd hrk_le hrk_lt hrk_nz hrk_bnd
          hmk_le hmk_lt hmk_nz hmk_bnd
          hct2_len hct2_nz hct2_bnd
          hmac_le hmac_lt hmac_nz hmac_bnd
        rw [← hres_eq] at hout_asm
        have hlog_fold :
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
              LogFilterOff pl dqLog logVal :=
          pure_sepConj_intro_left hlog_le Entails.rfl
        sep_rw [hout_asm, hlog_fold]
        have hpost_ex :
            (SendCt2OutOwn m.Block outPtr .full res ∗
             ptsToUninit selfPtr 0x80 ∗
             m.Heap physAfter slotsAfter ∗
             LogFilterOff pl dqLog logVal) ⊢
            ∃ₛ paF saF : Nat,
              ⌜pa - physNeed ≤ paF ∧ sa - slotsNeed ≤ saF⌝ ∗
              SendCt2OutOwn m.Block outPtr .full res ∗
              ptsToUninit selfPtr 0x80 ∗
              m.Heap paF saF ∗
              LogFilterOff pl dqLog logVal := by
          refine Entails.trans ?_ (sepExists_intro _ physAfter)
          refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
          exact pure_sepConj_intro_left ⟨hpa_fin, hsa_fin⟩ Entails.rfl
        sep_rw [hpost_ex]
        sym_ret

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue
