/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecSz  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqHeadlineTightRam  -- proof-setup: allow-public-import

/-!
# Concrete codec hypothesis `hcc` for the tight T1 headlines (`PqCodecHcc`, E8.4a)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqCodecHcc

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Iface GameCodec CostedReduction pqAtomicSig pqAtomicOps
  atomicBaseSamplers)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode)
open Computational.Proofs.WordRAM.Compile.PqCodecSz (pqCodecSz pqCodecSz_tD pqCodecSz_tS)
open Computational.Proofs.WordRAM.Compile.PqHeadlineTight (pqProg1LinT t1_single_tight_io)
open Computational.Proofs.WordRAM.Compile.PqHeadlineTightRam (ramTime16)

/-- **Concrete `hcc`**, `(cC, cC0) = (2, 0)`: `64 ≤ w`, `92 ≤ n`. -/
theorem pqCodecSz_hcc {w n : Nat} (hw : 64 ≤ w) (hn : 92 ≤ n) :
    (pqCodecSz w (n / w) (n / w)).tD + (pqCodecSz w (n / w) (n / w)).tS ≤ 2 * (n + 1) + 0 := by
  rw [pqCodecSz_tD, pqCodecSz_tS]
  have := Nat.div_le_div_left (a := n) hw (by norm_num)
  omega

/-- **Single-stage tight T1 with the real codec `pqCodecSz w (n/w) (n/w)` within `ramTime16`.** -/
theorem t1_single_codecSz_ramTime16 {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (B_A κq q W : Nat) (hκ : κq ≤ 1377) (hb : B_A + w + 66 ≤ W) (hnW : w ≤ W)
    (FB HB dst n : Nat) (hn : 92 ≤ n) (a bT s : Nat)
    (hio : R.ioTotal q W ≤ a * ((q + 1) * (n / 256 + 1)) + bT * R.totalCost q)
    (hs : 1377 * (n / 256 + 1) ≤ s * (n + 1))
    (hT : 1412 + 1377 * bT ≤ 2 ^ 16) (hK : 22 + s * a ≤ 1024) :
    let P := pqProg1LinT I hI tc R w hw B_A κq (pqCodecSz w (n / w) (n / w)) FB HB dst
    P.tInit + q * P.tStep + P.tFin ≤ ramTime16 (R.totalCost q) q n := by
  have h := t1_single_tight_io I hI tc R w hw B_A κq q W hκ hb hnW
    (pqCodecSz w (n / w) (n / w)) FB HB dst 2 0 n (pqCodecSz_hcc hw hn)
  have hio1 : 1377 * (a * ((q + 1) * (n / 256 + 1))) ≤ s * a * ((q + 1) * (n + 1)) := by
    have e1 : 1377 * (a * ((q + 1) * (n / 256 + 1))) = a * (q + 1) * (1377 * (n / 256 + 1)) := by ring
    have e2 : s * a * ((q + 1) * (n + 1)) = a * (q + 1) * (s * (n + 1)) := by ring
    rw [e1, e2]; exact Nat.mul_le_mul_left _ hs
  have hio2 := Nat.mul_le_mul_left 1377 hio
  have hK' : 22 * (q + 1) * (n + 1) + s * a * ((q + 1) * (n + 1)) ≤ 1024 * ((q + 1) * (n + 1)) := by
    have e : 22 * (q + 1) * (n + 1) + s * a * ((q + 1) * (n + 1)) = (22 + s * a) * ((q + 1) * (n + 1)) := by ring
    rw [e]; exact Nat.mul_le_mul_right _ hK
  have hT' : 1412 * R.totalCost q + 1377 * (bT * R.totalCost q) ≤ 2 ^ 16 * R.totalCost q := by
    have e : 1412 * R.totalCost q + 1377 * (bT * R.totalCost q) = (1412 + 1377 * bT) * R.totalCost q := by ring
    rw [e]; exact Nat.mul_le_mul_right _ hT
  dsimp only at h ⊢; unfold ramTime16; rw [Nat.mul_add] at hio2
  generalize 22 * (q + 1) * (n + 1) = K' at *
  generalize s * a * ((q + 1) * (n + 1)) = Z at *
  generalize 1377 * (a * ((q + 1) * (n / 256 + 1))) = Y at *
  generalize 1377 * (bT * R.totalCost q) = V at *
  omega

end Computational.Proofs.WordRAM.Compile.PqCodecHcc
