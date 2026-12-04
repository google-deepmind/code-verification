/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 `dec2` `rej_sample` 24-Byte Chunk Proof (`subAtom 1001`) (`KyberSampleRej2`)

Backward-induction 8-triple proof (`t = 7 .. 0`) and full `272`-halfword slot theorem `rejChunk24_dec2_seg_ok`
for `rejInnerDec2SegAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2

open Arm64 (leBytes16)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D2W32 rej12D1W32_truncate16 rej12D2W32_truncate16
  parseRej12Triple parseRej12Chunk24 packHalfwordsLE rejWriteCandidates
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerDec2SegAtom
  RejInnerKeep rejInnerKeep_trans RejStageAt rejStage_after_strh rejStage_miss rejChunk24_of_t0
  ptsTo_packHalfwords_cons ptsTo_merge_cand bind_regs_code
  outBase_cur_bnd slot_outBase_bnd bv64_ofNat_shl1_add2 bv64_ofNat_add1 evalBitfield_bfi84_w32
  d1_lt_of_ule d1_not_lt_of_not_ule d1_not_lt_of_hi d1_lt_of_not_hi
  d1_not_lt_of_uge3329 d1_lt_of_not_uge3329
  d2_lt_of_ule d2_not_lt_of_not_ule d2_not_lt_of_hi d2_lt_of_not_hi
  d2_lt_of_ult3329 d2_not_lt_of_not_ult3329 d2_not_lt_of_uge3329 d2_lt_of_not_uge3329
)

private theorem simd_eta (v : Carbon.SimdRegs) :
    ({ v0 := v.v0, v1 := v.v1, v2 := v.v2, v3 := v.v3, v4 := v.v4, v5 := v.v5, v6 := v.v6, v7 := v.v7,
       v8 := v.v8, v9 := v.v9, v10 := v.v10, v11 := v.v11, v12 := v.v12, v13 := v.v13, v14 := v.v14, v15 := v.v15,
       v16 := v.v16, v17 := v.v17, v18 := v.v18, v19 := v.v19, v20 := v.v20, v21 := v.v21, v22 := v.v22, v23 := v.v23,
       v24 := v.v24, v25 := v.v25, v26 := v.v26, v27 := v.v27, v28 := v.v28, v29 := v.v29, v30 := v.v30, v31 := v.v31 } : Carbon.SimdRegs) = v := by
  cases v; rfl

macro "prove_keep" : tactic => `(tactic|
  (unfold RejInnerKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first | rfl | (symm; assumption) | exact simd_eta _))

private def hwD1_64 (b0 b1 : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.truncate 32
    (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))

private def hwLsr4_64 (b1 : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.truncate 32
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4))
    else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b1).sshiftRight 4)
    else
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)))))

private def hwD2_64 (b1 b2 : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.truncate 32 (hwLsr4_64 b1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)))

private theorem hwD1_w32_eq (b0 b1 : BitVec 8) :
    (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)) =
    (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32 := by
  ext i _; dsimp only [Arm64.evalBitfield]; simp (config := { decide := true })

private theorem hwD1_u16_eq (b0 b1 : BitVec 8) :
    (hwD1_64 b0 b1).truncate 16 = BitVec.ofNat 16 (rej12D1 b0 b1) := by
  have h16 : (hwD1_64 b0 b1).truncate 16 =
      ((Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32).truncate 16 := by
    rw [← hwD1_w32_eq]; ext i _; dsimp only [hwD1_64]; simp [BitVec.truncate]
  rw [h16, evalBitfield_bfi84_w32, rej12D1W32_truncate16]

private theorem hwD2_w32_eq (b1 b2 : BitVec 8) :
    BitVec.truncate 32 (hwLsr4_64 b1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) = rej12D2W32 b1 b2 := by
  ext i hi; dsimp only [hwLsr4_64, rej12D2W32]; simp (config := { decide := true })
  rcases (by omega : i < 4 ∨ 4 ≤ i) with hlt4 | hge4
  · have h1 : 4 + i < 64 := by omega
    have h2 : 4 + i < 32 := by omega
    simp [h1, h2]
  · have hb : b1.getLsbD (4 + i) = false := BitVec.getLsbD_of_ge b1 (4 + i) (by omega)
    simp [hb]

private theorem hwD2_u16_eq (b1 b2 : BitVec 8) :
    (hwD2_64 b1 b2).truncate 16 = BitVec.ofNat 16 (rej12D2 b1 b2) := by
  have h16 : (hwD2_64 b1 b2).truncate 16 = (rej12D2W32 b1 b2).truncate 16 := by
    rw [← hwD2_w32_eq]; ext i _; dsimp only [hwD2_64]; simp [BitVec.truncate]
  rw [h16, rej12D2W32_truncate16]

private theorem parseRej12Triple_def (b0 b1 b2 : BitVec 8) :
    parseRej12Triple b0 b1 b2 =
      (if rej12D1 b0 b1 < mlkemQ then [rej12D1 b0 b1] else []) ++
      (if rej12D2 b1 b2 < mlkemQ then [rej12D2 b1 b2] else []) := rfl

private theorem hw_d1_ule (b0 b1 : BitVec 8)
    (h : (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)) ≤ BitVec.truncate 32 3328#64) :
    rej12D1 b0 b1 < mlkemQ := by rw [hwD1_w32_eq] at h; exact d1_lt_of_ule b0 b1 h

private theorem hw_d1_not_ule (b0 b1 : BitVec 8)
    (h : ¬ ((BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)) ≤ BitVec.truncate 32 3328#64)) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by rw [hwD1_w32_eq] at h; exact d1_not_lt_of_not_ule b0 b1 h

private theorem hw_d1_hi (b0 b1 : BitVec 8)
    (h : BitVec.truncate 32 3328#64 < (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by rw [hwD1_w32_eq] at h; exact d1_not_lt_of_hi b0 b1 h

private theorem hw_d1_not_hi (b0 b1 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 3328#64 < (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)))) :
    rej12D1 b0 b1 < mlkemQ := by rw [hwD1_w32_eq] at h; exact d1_lt_of_not_hi b0 b1 h

private theorem hw_d1_uge3329 (b0 b1 : BitVec 8)
    (h : BitVec.truncate 32 3329#64 ≤ (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by rw [hwD1_w32_eq] at h; exact d1_not_lt_of_uge3329 b0 b1 h

private theorem hw_d1_not_uge3329 (b0 b1 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 3329#64 ≤ (BitVec.truncate 32 (b0.zeroExtend 64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (b1.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)))) :
    rej12D1 b0 b1 < mlkemQ := by rw [hwD1_w32_eq] at h; exact d1_lt_of_not_uge3329 b0 b1 h

private theorem hw_d2_ule (b1 b2 : BitVec 8)
    (h : BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) ≤ BitVec.truncate 32 3328#64) :
    rej12D2 b1 b2 < mlkemQ := by rw [hwD2_w32_eq] at h; exact d2_lt_of_ule b1 b2 h

private theorem hw_d2_not_ule (b1 b2 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) ≤ BitVec.truncate 32 3328#64)) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by rw [hwD2_w32_eq] at h; exact d2_not_lt_of_not_ule b1 b2 h

private theorem hw_d2_hi (b1 b2 : BitVec 8)
    (h : BitVec.truncate 32 3328#64 < BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by rw [hwD2_w32_eq] at h; exact d2_not_lt_of_hi b1 b2 h

private theorem hw_d2_not_hi (b1 b2 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 3328#64 < BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)))) :
    rej12D2 b1 b2 < mlkemQ := by rw [hwD2_w32_eq] at h; exact d2_lt_of_not_hi b1 b2 h

private theorem hw_d2_ult3329 (b1 b2 : BitVec 8)
    (h : BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) < BitVec.truncate 32 3329#64) :
    rej12D2 b1 b2 < mlkemQ := by rw [hwD2_w32_eq] at h; exact d2_lt_of_ult3329 b1 b2 h

private theorem hw_d2_not_ult3329 (b1 b2 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) < BitVec.truncate 32 3329#64)) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by rw [hwD2_w32_eq] at h; exact d2_not_lt_of_not_ult3329 b1 b2 h

private theorem hw_d2_uge3329 (b1 b2 : BitVec 8)
    (h : BitVec.truncate 32 3329#64 ≤ BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by rw [hwD2_w32_eq] at h; exact d2_not_lt_of_uge3329 b1 b2 h

private theorem hw_d2_not_uge3329 (b1 b2 : BitVec 8)
    (h : ¬ (BitVec.truncate 32 3329#64 ≤ BitVec.truncate 32 (hwLsr4_64 b1 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)))) :
    rej12D2 b1 b2 < mlkemQ := by rw [hwD2_w32_eq] at h; exact d2_lt_of_not_uge3329 b1 b2 h

private theorem rejDec2_t7_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 1
      (if trackB then 0x2e8#64 else 0x15c#64) (if rej12D2 b22 b23 < mlkemQ then [rej12D2 b22 b23] else []) (fun r => r.x17 = b22.zeroExtend 64 ∧ r.x18 = b23.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 ⟨hx17, hx18⟩ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b22 b23 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b22 b23 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x2f8#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h15C h16C h17C; simp only [hy, ↓reduceIte, List.length_singleton] at hcont
    have hrbC : rbC = { rbC with x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b22 b23 } := by
      cases rbC; dsimp only at *; subst h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step; sym_step; try simp only [BitVec.add_zero]
      refine bind_regs_code fun rb' hrb' => ?_
      have hm := ptsTo_merge_cand (w := w) (c := rej12D2 b22 b23) (cs := []) hbnd
      refine Carbon.Reaches.mono_pre ?_ (hcont rb' (rejInnerKeep_trans hkC (by rw [hrb']; prove_keep))
        (by rw [hrb']) (by rw [hrb']; exact bv64_ofNat_add1 k))
      have htr : leBytes16 _ = leBytes16 (BitVec.ofNat 16 (rej12D2 b22 b23)) := congrArg leBytes16 (hwD2_u16_eq b22 b23)
      rw [htr, bv64_ofNat_shl1_add2, ← hm]; dsimp only [rejWriteCandidates]; sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b22.zeroExtend 64, x18 := b23.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17 hx18; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17 hx18
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hhi)
  · simp only [decide_eq_true_eq] at hhi; have hn := hw_d2_hi b22 b23 hhi; try simp only [BitVec.add_zero]
    simp only [hn, ↓reduceIte, List.length_nil, Nat.add_zero, rejWriteCandidates] at hcont
    exact bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre (by sep_perm) (hcont rb' (by rw [hrb']; prove_keep) (by rw [hrb']) (by rw [hrb']))
  · simp only [decide_eq_false_iff_not] at hhi; sym_step
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b22 b23 hhi) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_true_eq] at hhi; have hn := hw_d2_hi b22 b23 hhi; try simp only [BitVec.add_zero]
    simp only [hn, ↓reduceIte, List.length_nil, Nat.add_zero, rejWriteCandidates] at hcont
    exact bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre (by sep_perm) (hcont rb' (by rw [hrb']; prove_keep) (by rw [hrb']) (by rw [hrb']))
  · simp only [decide_eq_false_iff_not] at hhi
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b22 b23 hhi) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 2
      (if trackB then 0x2c8#64 else 0x144#64) (parseRej12Triple b21 b22 b23) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b21 b22 b23] at hcont
  have hhit : rej12D1 b21 b22 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x0 = hwD1_64 b21 b22 → rbC.x17 = b22.zeroExtend 64 → rbC.x18 = b23.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x2e0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C h18C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x0 := hwD1_64 b21 b22, x17 := b22.zeroExtend 64, x18 := b23.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C h18C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t7_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) ⟨by rw [hrbM], by rw [hrbM]⟩ (hwD1_u16_eq b21 b22) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b21 b22 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b21 b22 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t7_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b21 b22 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t7_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b21 b22 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
private theorem rejDec2_t6_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 3
      (if trackB then 0x2b0#64 else 0x134#64) ((if rej12D2 b19 b20 < mlkemQ then [rej12D2 b19 b20] else []) ++ (parseRej12Triple b21 b22 b23)) (fun r => r.x17 = b19.zeroExtend 64 ∧ r.x18 = b20.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 ⟨hx17, hx18⟩ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b19 b20 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b19 b20 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x2c0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b19 b20 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b19 b20) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b19.zeroExtend 64, x18 := b20.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17 hx18; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17 hx18
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b19 b20 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b19 b20 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b19 b20 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b19 b20 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 4
      (if trackB then 0x290#64 else 0x11c#64) (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b18 b19 b20] at hcont
  have hhit : rej12D1 b18 b19 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x0 = hwD1_64 b18 b19 → rbC.x17 = b19.zeroExtend 64 → rbC.x18 = b20.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x2a8#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C h18C; simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x0 := hwD1_64 b18 b19, x17 := b19.zeroExtend 64, x18 := b20.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C h18C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t6_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) ⟨by rw [hrbM], by rw [hrbM]⟩ (hwD1_u16_eq b18 b19) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b18 b19 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b18 b19 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t6_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b18 b19 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t6_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b18 b19 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
private theorem rejDec2_t5_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 5
      (if trackB then 0x278#64 else 0x10c#64) ((if rej12D2 b16 b17 < mlkemQ then [rej12D2 b16 b17] else []) ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))) (fun r => r.x17 = b16.zeroExtend 64 ∧ r.x18 = b17.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 ⟨hx17, hx18⟩ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b16 b17 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b16 b17 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x288#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b16 b17 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b16 b17) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b16.zeroExtend 64, x18 := b17.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17 hx18; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17 hx18
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b16 b17 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b16 b17 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b16 b17 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b16 b17 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 6
      (if trackB then 0x258#64 else 0xf4#64) (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b15 b16 b17] at hcont
  have hhit : rej12D1 b15 b16 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x0 = hwD1_64 b15 b16 → rbC.x17 = b16.zeroExtend 64 → rbC.x18 = b17.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x270#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C h18C; simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x0 := hwD1_64 b15 b16, x17 := b16.zeroExtend 64, x18 := b17.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C h18C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t5_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) ⟨by rw [hrbM], by rw [hrbM]⟩ (hwD1_u16_eq b15 b16) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b15 b16 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b15 b16 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t5_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b15 b16 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t5_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) ⟨by rw [hrbC], by rw [hrbC]⟩ hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b15 b16 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]))
private theorem rejDec2_t4_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 7
      (if trackB then 0x23c#64 else 0xe0#64) ((if rej12D2 b13 b14 < mlkemQ then [rej12D2 b13 b14] else []) ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))) (fun r => r.x17 = b13.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 hx17 hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b13 b14 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b13 b14 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x250#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b13 b14 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b13 b14) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b13.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b13 b14 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b13 b14 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b13 b14 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b13 b14 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 8
      (if trackB then 0x220#64 else 0xcc#64) (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b12 b13 b14] at hcont
  have hhit : rej12D1 b12 b13 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x18 = hwD1_64 b12 b13 → rbC.x17 = b13.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x234#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C; simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x18 := hwD1_64 b12 b13, x17 := b13.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t4_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (hwD1_u16_eq b12 b13) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b12 b13 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b12 b13 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t4_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b12 b13 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t4_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b12 b13 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
private theorem rejDec2_t3_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 9
      (if trackB then 0x204#64 else 0xb8#64) ((if rej12D2 b10 b11 < mlkemQ then [rej12D2 b10 b11] else []) ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))))) (fun r => r.x17 = b10.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 hx17 hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b10 b11 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b10 b11 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x218#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b10 b11 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b10 b11) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b10.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b10 b11 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b10 b11 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b10 b11 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b10 b11 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 10
      (if trackB then 0x1e8#64 else 0xa4#64) (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))))) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b9 b10 b11] at hcont
  have hhit : rej12D1 b9 b10 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x18 = hwD1_64 b9 b10 → rbC.x17 = b10.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x1fc#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C; simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x18 := hwD1_64 b9 b10, x17 := b10.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t3_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (hwD1_u16_eq b9 b10) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b9 b10 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b9 b10 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t3_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b9 b10 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t3_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b9 b10 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
private theorem rejDec2_t2_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 11
      (if trackB then 0x1cc#64 else 0x90#64) ((if rej12D2 b7 b8 < mlkemQ then [rej12D2 b7 b8] else []) ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))))) (fun r => r.x17 = b7.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 hx17 hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b7 b8 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b7 b8 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x1e0#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b7 b8 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b7 b8) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b7.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b7 b8 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b7 b8 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b7 b8 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b7 b8 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 12
      (if trackB then 0x1b0#64 else 0x7c#64) (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))))) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  rw [parseRej12Triple_def b6 b7 b8] at hcont
  have hhit : rej12D1 b6 b7 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k →
      rbC.x18 = hwD1_64 b6 b7 → rbC.x17 = b7.zeroExtend 64 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x1c4#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C hd1C h17C; simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x18 := hwD1_64 b6 b7, x17 := b7.zeroExtend 64 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C hd1C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t2_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (hwD1_u16_eq b6 b7) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_ule b6 b7 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b6 b7 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t2_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d1_hi b6 b7 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t2_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d1_not_hi b6 b7 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]))
private theorem rejDec2_t1_d2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) (trackB : Bool) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 13
      (if trackB then 0x194#64 else 0x68#64) ((if rej12D2 b4 b5 < mlkemQ then [rej12D2 b4 b5] else []) ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))))))) (fun r => r.x17 = b4.zeroExtend 64) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 hx17 hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hhit : rej12D2 b4 b5 < mlkemQ → ∀ rbC : MachineRegs, RejInnerKeep rb rbC →
      rbC.x13 = bufPtr + 11#64 → rbC.x15 = outBase → rbC.x16 = BitVec.ofNat 64 k → rbC.x17 = hwD2_64 b4 b5 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x1a8#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post := by
    intro hy rbC hkC h13C h15C h16C h17C; simp only [hy, ↓reduceIte, List.singleton_append] at hcont
    have hrbC : rbC = { rbC with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := hwD2_64 b4 b5 } := by
      cases rbC; dsimp only at *; subst h13C h15C h16C h17C; rfl
    rw [hrbC]; clear hrbC
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (rejInnerKeep_trans hkC (by rw [hrbM]; prove_keep)) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) trivial (hwD2_u16_eq b4 b5) hcont); sep_perm
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k, x17 := b4.zeroExtend 64 } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16 hx17; rfl
  rw [hrb]; clear hrb hx15 hx16 hx17
  cases trackB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (sym_steps; sym_branch hc)
  · simp only [decide_eq_true_eq] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_ule b4 b5 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d2_not_ule b4 b5 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_true_eq] at hc; have hn := hw_d2_hi b4 b5 hc; simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc
    exact bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre (by sep_perm) (hhit (hw_d2_not_hi b4 b5 hc) rbC (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl))
private theorem rejDec2_t1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    RejStageAt onExit rejInnerDec2SegAtom pl bufPtr outBase dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] 14 0x54#64 (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))))))) (fun _ => True) := by
  intro k remWs hrem hk hbase rb R post hx13 hx15 hx16 _ hcont
  have hbnd := outBase_cur_bnd (by omega) hk hbase
  have hrb : rb = { rb with x13 := bufPtr + 11#64, x15 := outBase, x16 := BitVec.ofNat 64 k } := by
    cases rb; dsimp only at *; subst hx13 hx15 hx16; rfl
  rw [hrb]; clear hrb hx15 hx16
  rw [parseRej12Triple_def b3 b4 b5] at hcont
  sym_steps; sym_branch hc
  · simp only [decide_eq_true_eq] at hc; have hy := hw_d1_ule b3 b4 hc
    simp only [hy, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    cases remWs with
    | nil => simp at hrem
    | cons w ws =>
      simp only [List.length_cons] at hrem hk; rw [ptsTo_packHalfwords_cons hbnd]; sym_step; sym_step
      refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_ (rejStage_after_strh (rb0 := rb) (rbM := rbM) (dq := dq) (R := R) (w := w) (ws := ws) (rejDec2_t1_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 true) (by omega) hk hbase (by rw [hrbM]; prove_keep) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (hwD1_u16_eq b3 b4) hcont); sep_perm
  · simp only [decide_eq_false_iff_not] at hc; have hn := hw_d1_not_ule b3 b4 hc
    simp only [hn, ↓reduceIte, List.nil_append] at hcont
    refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_ (rejStage_miss (rb0 := rb) (rbC := rbC) (dq := dq) (R := R) (remWs := remWs) (rejDec2_t1_d2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 false) (by omega) hk hbase (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) hcont); sep_perm

private theorem rejDec2_t0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8}
    {pos : Nat} (hpos : pos < 256) (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    {win16 : List (BitVec 16)} (hwin : win16.length = 16)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 pos) (hx12 : rb.x12 = slotPtr) (hx13 : rb.x13 = bufPtr + 11#64)
    (hcont : ∀ rb' : MachineRegs, RejInnerKeep rb rb' →
      rb'.x16 = BitVec.ofNat 64 ((parseRej12Triple b0 b1 b2 ++ (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23))))))))).length →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full
            (packHalfwordsLE (rejWriteCandidates win16 0 (parseRej12Triple b0 b1 b2 ++ (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))))))))) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x18#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full (packHalfwordsLE win16) ∗ R) post := by
  let outBase := slotPtr + (BitVec.ofNat 64 pos <<< 1)
  have hbase : outBase.toNat + 32 ≤ 2 ^ 64 := slot_outBase_bnd hslot hpos
  have hz0 : outBase + (BitVec.ofNat 64 0 <<< 1) = outBase := BitVec.add_zero outBase
  have hz2 : outBase + 2#64 = outBase + (BitVec.ofNat 64 1 <<< 1) := by
    have h := bv64_ofNat_shl1_add2 outBase 0; rwa [hz0] at h
  have hrb : rb = { rb with x11 := BitVec.ofNat 64 pos, x12 := slotPtr, x13 := bufPtr + 11#64 } := by
    cases rb; dsimp only at *; subst hx11 hx12 hx13; rfl
  rw [hrb]; clear hrb
  rw [parseRej12Triple_def b0 b1 b2] at hcont
  sym_steps; sym_branch hhs
  · simp only [decide_eq_true_eq] at hhs; have hn1 := hw_d1_uge3329 b0 b1 hhs
    simp only [hn1, ↓reduceIte, List.nil_append] at hcont
    sym_steps; sym_branch hlo2
    · simp only [decide_eq_true_eq] at hlo2; have hy2 := hw_d2_ult3329 b1 b2 hlo2
      simp only [hy2, ↓reduceIte, List.singleton_append] at hcont
      cases win16 with
      | nil => simp at hwin
      | cons w ws =>
        simp only [List.length_cons] at hwin
        have hb0 := outBase_cur_bnd (k := 0) (remWs := w :: ws) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hbase
        change Reaches _ _ (CodeAtomLoaded _ _ ∗ regsOwn _ ∗ ptsTo _ _ _ ∗ ptsTo outBase .full _ ∗ _) _
        rw [← hz0, ptsTo_packHalfwords_cons hb0]; sym_step; sym_step
        refine bind_regs_code fun rbM hrbM => Carbon.Reaches.mono_pre ?_
          (rejStage_after_strh (rb0 := rb) (rbM := rbM) (bufPtr := bufPtr) (outBase := outBase) (dq := dq) (R := R) (rejDec2_t1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23) (k := 0) (w := w) (ws := ws) (by omega) (by omega) hbase
            (by rw [hrbM]; prove_keep) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl) trivial
            (hwD2_u16_eq b1 b2)
            (fun rb' hk' _ hx16' => by simp only [Nat.zero_add] at hx16'; dsimp only [outBase] at hz0 ⊢; rw [hz0]; exact hcont rb' hk' hx16'))
        dsimp only [hwD2_64, hwLsr4_64]; sep_perm
    · simp only [decide_eq_false_iff_not] at hlo2; have hn2 := hw_d2_not_ult3329 b1 b2 hlo2
      simp only [hn2, ↓reduceIte, List.nil_append] at hcont; sym_step
      refine bind_regs_code fun rbC hrbC => Carbon.Reaches.mono_pre ?_
        (rejStage_miss (rb0 := rb) (rbC := rbC) (bufPtr := bufPtr) (outBase := outBase) (dq := dq) (R := R) (rejDec2_t1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23) (k := 0) (remWs := win16) (by omega) (by omega) hbase
          (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) trivial
          (fun rb' hk' _ hx16' => by simp only [Nat.zero_add] at hx16'; dsimp only [outBase] at hz0 ⊢; rw [hz0]; exact hcont rb' hk' hx16'))
      dsimp only [outBase] at hz0 ⊢; rw [hz0]; sep_perm
  · simp only [decide_eq_false_iff_not] at hhs; have hy1 := hw_d1_not_uge3329 b0 b1 hhs
    simp only [hy1, ↓reduceIte, List.cons_append, List.nil_append] at hcont
    cases win16 with
    | nil => simp at hwin
    | cons w1 ws1 =>
      simp only [List.length_cons] at hwin
      have hb0 := outBase_cur_bnd (k := 0) (remWs := w1 :: ws1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hbase
      have hb0' : outBase.toNat + 2 * (ws1.length + 1) ≤ 2 ^ 64 := by rwa [hz0] at hb0
      change Reaches _ _ (CodeAtomLoaded _ _ ∗ regsOwn _ ∗ ptsTo _ _ _ ∗ ptsTo outBase .full _ ∗ _) _
      rw [ptsTo_packHalfwords_cons hb0']; sym_steps; sym_branch hhs2
      · simp only [decide_eq_true_eq] at hhs2; have hn2 := hw_d2_uge3329 b1 b2 hhs2
        simp only [hn2, ↓reduceIte, List.nil_append] at hcont
        refine bind_regs_code fun rbC hrbC => ?_
        have hstep := rejStage_miss (rb0 := rb) (rbC := rbC) (bufPtr := bufPtr) (outBase := outBase) (dq := dq) (rejDec2_t1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23) (k := 1) (remWs := ws1)
          (R := ptsTo outBase .full (leBytes16 (BitVec.ofNat 16 (rej12D1 b0 b1))) ∗ R)
          (by omega) (by omega) hbase
          (by rw [hrbC]; prove_keep) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) trivial
          (fun rb' hk' _ hx16' => by
            have hm1 := ptsTo_merge_cand (outBase := outBase) (k := 0) (w := w1)
              (ws := ws1) (c := rej12D1 b0 b1) (cs := (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))))))) hb0
            try rw [Nat.zero_add] at hm1
            rw [hz0] at hm1
            refine Carbon.Reaches.mono_pre ?_ (hcont rb' hk' (by rw [hx16']; apply congrArg (BitVec.ofNat 64); dsimp only [List.length]; omega))
            change _ ⊢ (_ ∗ _ ∗ _ ∗ ptsTo outBase .full _ ∗ _); rw [← hm1]; sep_perm)
        refine Carbon.Reaches.mono_pre ?_ hstep
        have heq1 : leBytes16 _ = leBytes16 (BitVec.ofNat 16 (rej12D1 b0 b1)) := congrArg leBytes16 (hwD1_u16_eq b0 b1)
        dsimp only [hwD1_64] at heq1; rw [hz2, heq1]; sep_perm
      · simp only [decide_eq_false_iff_not] at hhs2; have hy2 := hw_d2_not_uge3329 b1 b2 hhs2
        simp only [hy2, ↓reduceIte, List.singleton_append] at hcont
        cases ws1 with
        | nil => simp at hwin
        | cons w2 ws2 =>
          simp only [List.length_cons] at hwin
          have hb1 := outBase_cur_bnd (k := 1) (remWs := w2 :: ws2) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hbase
          rw [hz2, ptsTo_packHalfwords_cons hb1]; sym_step; sym_step
          refine bind_regs_code fun rbM hrbM => ?_
          have hstep := rejStage_after_strh (rb0 := rb) (rbM := rbM) (bufPtr := bufPtr) (outBase := outBase) (dq := dq) (rejDec2_t1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23) (k := 1) (w := w2) (ws := ws2)
            (R := ptsTo outBase .full (leBytes16 (BitVec.ofNat 16 (rej12D1 b0 b1))) ∗ R)
            (by omega) (by omega) hbase
            (by rw [hrbM]; prove_keep) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl) trivial
            (hwD2_u16_eq b1 b2)
            (fun rb' hk' _ hx16' => by
              have hm1 := ptsTo_merge_cand (outBase := outBase) (k := 0) (w := w1)
                (ws := w2 :: ws2) (c := rej12D1 b0 b1) (cs := rej12D2 b1 b2 :: (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ (parseRej12Triple b21 b22 b23)))))))) hb0
              try rw [Nat.zero_add] at hm1
              rw [hz0] at hm1
              refine Carbon.Reaches.mono_pre ?_ (hcont rb' hk' (by rw [hx16']; apply congrArg (BitVec.ofNat 64); simp only [List.length_cons]; omega))
              change _ ⊢ (_ ∗ _ ∗ _ ∗ ptsTo outBase .full _ ∗ _); rw [← hm1]; sep_perm)
          refine Carbon.Reaches.mono_pre ?_ hstep
          have heq1 : leBytes16 _ = leBytes16 (BitVec.ofNat 16 (rej12D1 b0 b1)) := congrArg leBytes16 (hwD1_u16_eq b0 b1)
          dsimp only [hwD1_64] at heq1; rw [heq1]; dsimp only [hwD2_64, hwLsr4_64]; sep_perm

/-- Full 24-byte inner chunk step (`+0x018` -> `+0x000`) on `rejInnerDec2SegAtom` over a `272`-halfword slot. -/
theorem rejChunk24_dec2_seg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {chunk24 : List (BitVec 8)}
    {pos : Nat} {hws : List (BitVec 16)}
    (hc24 : chunk24.length = 24) (hhws : hws.length = 272) (hpos : pos < 256)
    (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 pos) (hx12 : rb.x12 = slotPtr) (hx13 : rb.x13 = bufPtr + 11#64)
    (hcont : ∀ rb' : MachineRegs, RejInnerKeep rb rb' →
      rb'.x16 = BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq chunk24 ∗
          ptsTo slotPtr .full
            (packHalfwordsLE (rejWriteCandidates hws pos (parseRej12Chunk24 chunk24))) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x18#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post :=
  rejChunk24_of_t0 hc24 hhws hpos hslot
    (fun hwin _ _ _ hx11' hx12' hx13' hc' => rejDec2_t0 hpos hslot hwin hx11' hx12' hx13' hc')
    hx11 hx12 hx13 hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2
