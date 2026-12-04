/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.SymExec.BlockChunk
meta import Lean
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

/-!
# `PortableVector::deserialize_{4, 5, 11}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize`)

Re-exports `PortableDeserializeBase` (`deserialize_4` and `deserialize_5`) and proves the `0-sorry`
`AbiCallOk` contract and `byteDecodeRaw` bit-unpacking bridge for `PortableVector::deserialize_11`
in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac SepProp Reaches ptsTo ptsTo_append ptsToUninit
  ptsToUninit_add regsOwn StackBelow)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom
  cst8_off2b0Atom
  cst8_off2b8Atom
  cst8_off2c0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize11Sym decodeCoeff16 deserializeChunk16Bytes getLsbD_decodeCoeff16
  ptsToUninit_8_split4 ptsTo_8_split4 shift1_1 shift1_2 shift1_5 shift1_7
)

/-! ## `PortableVector::deserialize_11` (`0-sorry`) -/

/-- Explicit 11-byte → 16-byte (`8 × i16`) unpacker for half of `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Half (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : BitVec 8) :
    List (BitVec 8) :=
  leBytes16 (b0.zeroExtend 16 ||| (((b1 &&& 0x07#8).zeroExtend 16) <<< 8)) ++
  leBytes16 (((b1 >>> 3).zeroExtend 16) ||| (((b2 &&& 0x3f#8).zeroExtend 16) <<< 5)) ++
  leBytes16 (((b2 >>> 6).zeroExtend 16) ||| (b3.zeroExtend 16 <<< 2) |||
    (((b4 &&& 0x01#8).zeroExtend 16) <<< 10)) ++
  leBytes16 (((b4 >>> 1).zeroExtend 16) ||| (((b5 &&& 0x0f#8).zeroExtend 16) <<< 7)) ++
  leBytes16 (((b5 >>> 4).zeroExtend 16) ||| (((b6 &&& 0x7f#8).zeroExtend 16) <<< 4)) ++
  leBytes16 (((b6 >>> 7).zeroExtend 16) ||| (b7.zeroExtend 16 <<< 1) |||
    (((b8 &&& 0x03#8).zeroExtend 16) <<< 9)) ++
  leBytes16 (((b8 >>> 2).zeroExtend 16) ||| (((b9 &&& 0x1f#8).zeroExtend 16) <<< 6)) ++
  leBytes16 (((b9 >>> 5).zeroExtend 16) ||| (b10.zeroExtend 16 <<< 3))

/-- Explicit 22-byte → 32-byte (`16 × i16`) unpacker for `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Out
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : List (BitVec 8) :=
  deserialize11Half b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ++
  deserialize11Half b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21

/-- `deserialize11Out` matches `deserializeChunk16Bytes 11` on the 22 input bytes. -/
theorem deserialize11Out_eq_chunk
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 =
      deserializeChunk16Bytes 11
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
         b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] := by
  let bs : List (BitVec 8) :=
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
     b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  have hbs : 8 * bs.length = 176 := rfl
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  change deserialize11Half b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ++
      deserialize11Half b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 =
    ((List.range 16).map fun i => leBytes16 (decodeCoeff16 11 bs i)).flatten
  rw [hr]
  dsimp only [deserialize11Half, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
  simp only [List.append_assoc]
  have hlane (i : Nat) (w : BitVec 16)
      (h : decodeCoeff16 11 bs i = w) : leBytes16 w = leBytes16 (decodeCoeff16 11 bs i) := by
    rw [h]
  refine congrArg₂ (· ++ ·) (hlane 0 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 1 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 2 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 3 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 4 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 5 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 6 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 7 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 8 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 9 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 10 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 11 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 12 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 13 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 14 _ ?_) (hlane 15 _ ?_)
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro r hr'
    rw [getLsbD_decodeCoeff16 11 bs _ r (by decide) (by omega)]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16
    all_goals first | omega | simp [bs, List.getD_eq_getElem?_getD]

private theorem ptsToUninit_32_split_deser11 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗
       ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2 ∗
       ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗
       ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2) := by
  have h1616 : (16 : Nat) + 16 ≤ 2 ^ 64 := by decide
  have h88 : (8 : Nat) + 8 ≤ 2 ^ 64 := by decide
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add h1616,
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add h88, ptsToUninit_add h88]
  rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl,
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsToUninit_8_split4 (p + 8#64), ptsToUninit_8_split4 (p + 24#64)]
  simp only [BitVec.add_assoc]
  change (ptsToUninit p 8 ∗
          (ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗
           ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2)) ∗
         (ptsToUninit (p + 16#64) 8 ∗
          (ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗
           ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2)) = _
  sep_perm

private theorem ptsTo_32_split_deser11 (p : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 16) :
    ptsTo p dq
      (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 ++
       leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7 ++
       leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11 ++
       leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15) =
      (ptsTo p dq (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3) ∗
       ptsTo (p + 8#64) dq (leBytes16 w4) ∗ ptsTo (p + 10#64) dq (leBytes16 w5) ∗
       ptsTo (p + 12#64) dq (leBytes16 w6) ∗ ptsTo (p + 14#64) dq (leBytes16 w7) ∗
       ptsTo (p + 16#64) dq (leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11) ∗
       ptsTo (p + 24#64) dq (leBytes16 w12) ∗ ptsTo (p + 26#64) dq (leBytes16 w13) ∗
       ptsTo (p + 28#64) dq (leBytes16 w14) ∗ ptsTo (p + 30#64) dq (leBytes16 w15)) := by
  let g0 := leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3
  let g1 := leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7
  let g2 := leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11
  let g3 := leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15
  have hg :
      (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 ++
       leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7 ++
       leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11 ++
       leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15) =
      (g0 ++ g1) ++ (g2 ++ g3) := by simp [g0, g1, g2, g3, List.append_assoc]
  rw [hg]
  have h1616 : (g0 ++ g1).length + (g2 ++ g3).length ≤ 2 ^ 64 := by change 16 + 16 ≤ 2 ^ 64; decide
  have h88_0 : g0.length + g1.length ≤ 2 ^ 64 := by change 8 + 8 ≤ 2 ^ 64; decide
  have h88_1 : g2.length + g3.length ≤ 2 ^ 64 := by change 8 + 8 ≤ 2 ^ 64; decide
  rw [ptsTo_append h1616, ptsTo_append h88_0, ptsTo_append h88_1]
  change (ptsTo p dq g0 ∗ ptsTo (p + 8#64) dq g1) ∗
      (ptsTo (p + 16#64) dq g2 ∗ ptsTo ((p + 16#64) + 8#64) dq g3) = _
  rw [show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [g0, g1, g2, g3]
  rw [ptsTo_8_split4 (p + 8#64) dq, ptsTo_8_split4 (p + 24#64) dq]
  simp only [BitVec.add_assoc]
  change (ptsTo p dq (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3) ∗
          (ptsTo (p + 8#64) dq (leBytes16 w4) ∗ ptsTo (p + 10#64) dq (leBytes16 w5) ∗
           ptsTo (p + 12#64) dq (leBytes16 w6) ∗ ptsTo (p + 14#64) dq (leBytes16 w7))) ∗
         (ptsTo (p + 16#64) dq (leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11) ∗
          (ptsTo (p + 24#64) dq (leBytes16 w12) ∗ ptsTo (p + 26#64) dq (leBytes16 w13) ∗
           ptsTo (p + 28#64) dq (leBytes16 w14) ∗ ptsTo (p + 30#64) dq (leBytes16 w15))) = _
  sep_perm

private theorem leBytes64_eq_leBytes16x4 {v : BitVec 64} {w0 w1 w2 w3 : BitVec 16}
    (h0 : v.extractLsb' 0 16 = w0)
    (h1 : v.extractLsb' 16 16 = w1)
    (h2 : v.extractLsb' 32 16 = w2)
    (h3 : v.extractLsb' 48 16 = w3) :
    leBytes64 v = leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 := by
  subst h0; subst h1; subst h2; subst h3
  dsimp only [leBytes64, leBytes16, List.cons_append, List.nil_append]
  have hb (s : Nat) (k : Nat) (hk : k ≤ 8) :
      (v.extractLsb' s 16).extractLsb' k 8 = v.extractLsb' (s + k) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show k + i < 16 by omega, Nat.add_assoc]
  rw [hb 0 0 (by decide), hb 0 8 (by decide),
      hb 16 0 (by decide), hb 16 8 (by decide),
      hb 32 0 (by decide), hb 32 8 (by decide),
      hb 48 0 (by decide), hb 48 8 (by decide)]

private theorem step_atom_bic4h_v1 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rb : Carbon.MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by atom_decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by atom_decide)
    (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdImmShift false true 0#4 7#3 22#5 31#5 1#5) := by atom_decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with
        v1 := (rb.simd.v1.truncate 64).zeroExtend 128 &&& 0x00ff00ff00ff00ff#128 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine Carbon.ObjLink.step_atom_pure_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec
    rfl ?_
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    have _ := hoff_u64
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hpc]
  exact hcont

private theorem step_atom_bic4h_v0 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [Carbon.SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rb : Carbon.MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by atom_decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by atom_decide)
    (hnone : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdImmShift false true 0#4 7#3 22#5 31#5 0#5) := by atom_decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with
        v0 := (rb.simd.v0.truncate 64).zeroExtend 128 &&& 0x00ff00ff00ff00ff#128 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine Carbon.ObjLink.step_atom_pure_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec
    rfl ?_
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    have _ := hoff_u64
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hpc]
  exact hcont

/-- Loaded persistent context for `PortableVector::deserialize_11`. -/
@[expose] def Deserialize11Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom pl ∗
  RODataAtomLoaded cst8_off2b0Atom pl ∗
  RODataAtomLoaded cst8_off2b8Atom pl ∗
  RODataAtomLoaded cst8_off2c0Atom pl

instance (pl : LinkPlacement) : Carbon.SepPersistent (Deserialize11Ctx pl) := by
  unfold Deserialize11Ctx; infer_instance

/-- AAPCS64 contract for `PortableVector::deserialize_11(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize11Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜22 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
       b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
       b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
    ptsTo rb.x8 .full
      (deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)

theorem deserialize11Spec_frameX16 (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem deserialize11Spec_frameX30 (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem cst2b0_word64 :
    word64OfBytesLE cst8_off2b0Atom.bytes 0 = 0x0007000200050008#64 := by decide

private theorem cst2b8_word64 :
    word64OfBytesLE cst8_off2b8Atom.bytes 0 = 0x0780000007e00700#64 := by decide

private theorem cst2c0_word64 :
    word64OfBytesLE cst8_off2c0Atom.bytes 0 = 0xfffffffafffd0000#64 := by decide

private theorem getLsbD_append8_8 (hi lo : BitVec 8) (k : Nat) :
    (hi ++ lo : BitVec 16).getLsbD k = if k < 8 then lo.getLsbD k else hi.getLsbD (k - 8) :=
  BitVec.getLsbD_append

private theorem getLsbD_append16_8 (hi : BitVec 16) (lo : BitVec 8) (k : Nat) :
    (hi ++ lo : BitVec 24).getLsbD k = if k < 8 then lo.getLsbD k else hi.getLsbD (k - 8) :=
  BitVec.getLsbD_append

private theorem getLsbD_append24_8 (hi : BitVec 24) (lo : BitVec 8) (k : Nat) :
    (hi ++ lo : BitVec 32).getLsbD k = if k < 8 then lo.getLsbD k else hi.getLsbD (k - 8) :=
  BitVec.getLsbD_append

private theorem getLsbD_append64 (hi lo : BitVec 64) (k : Nat) :
    (hi ++ lo : BitVec 128).getLsbD k = if k < 64 then lo.getLsbD k else hi.getLsbD (k - 64) :=
  BitVec.getLsbD_append

private theorem getLsbD_eq_false_of_ge {w : Nat} (x : BitVec w) (k : Nat) (h : w ≤ k) :
    x.getLsbD k = false := by
  unfold BitVec.getLsbD
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem getLsbD_mask8_64 (k : Nat) :
    (255#64).getLsbD k = decide (k < 8) := by
  by_cases hk : k < 64
  · have hfin : ∀ j : Fin 64, (255#64).getLsbD j.val = decide (j.val < 8) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]; simp [show ¬ (k < 8) by omega]

private theorem getLsbD_mask16_128 (k : Nat) :
    (65535#128).getLsbD k = decide (k < 16) := by
  by_cases hk : k < 128
  · have hfin : ∀ j : Fin 128, (65535#128).getLsbD j.val = decide (j.val < 16) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]; simp [show ¬ (k < 16) by omega]

private theorem getLsbD_mask_not48_63 (k : Nat) :
    (340282366920938463444928144833035370495#128).getLsbD k =
      decide (k < 48 ∨ (64 ≤ k ∧ k < 128)) := by
  by_cases hk : k < 128
  · have hfin : ∀ j : Fin 128,
        (340282366920938463444928144833035370495#128).getLsbD j.val =
          decide (j.val < 48 ∨ (64 ≤ j.val ∧ j.val < 128)) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]; simp [show ¬ (k < 48) by omega, hk]

private theorem getLsbD_mask_bic4h (k : Nat) :
    (71777214294589695#128).getLsbD k =
      decide (k < 8 ∨ (16 ≤ k ∧ k < 24) ∨ (32 ≤ k ∧ k < 40) ∨ (48 ≤ k ∧ k < 56)) := by
  by_cases hk : k < 128
  · have hfin : ∀ j : Fin 128,
        (71777214294589695#128).getLsbD j.val =
          decide (j.val < 8 ∨ (16 ≤ j.val ∧ j.val < 24) ∨ (32 ≤ j.val ∧ j.val < 40) ∨ (48 ≤ j.val ∧ j.val < 56)) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]
    simp [show ¬ (k < 8) by omega, show ¬ (k < 24) by omega, show ¬ (k < 40) by omega, show ¬ (k < 56) by omega]

private theorem getLsbD_mask_cst2b8 (k : Nat) :
    (0x0780000007e00700#64).getLsbD k =
      decide ((8 ≤ k ∧ k < 11) ∨ (21 ≤ k ∧ k < 27) ∨ (55 ≤ k ∧ k < 59)) := by
  by_cases hk : k < 64
  · have hfin : ∀ j : Fin 64,
        (0x0780000007e00700#64).getLsbD j.val =
          decide ((8 ≤ j.val ∧ j.val < 11) ∨ (21 ≤ j.val ∧ j.val < 27) ∨ (55 ≤ j.val ∧ j.val < 59)) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]
    simp [show ¬ (k < 11) by omega, show ¬ (k < 27) by omega, show ¬ (k < 59) by omega]

private theorem getLsbD_word4 (x3 x2 x1 x0 : BitVec 8) (k : Nat) :
    (x3 ++ x2 ++ x1 ++ x0 : BitVec 32).getLsbD k =
      if k < 8 then x0.getLsbD k
      else if k < 16 then x1.getLsbD (k - 8)
      else if k < 24 then x2.getLsbD (k - 16)
      else x3.getLsbD (k - 24) := by
  rw [getLsbD_append24_8, getLsbD_append16_8, getLsbD_append8_8]
  by_cases h8 : k < 8
  · simp only [h8, ↓reduceIte]
  · by_cases h16 : k < 16
    · simp only [h8, h16, show k - 8 < 8 by omega, ↓reduceIte]
    · by_cases h24 : k < 24
      · simp only [h8, h16, h24, show ¬(k - 8 < 8) by omega,
          show k - 8 - 8 = k - 16 by omega, show k - 16 < 8 by omega, ↓reduceIte]
      · simp only [h8, h16, h24, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega,
          show k - 8 - 8 - 8 = k - 24 by omega, ↓reduceIte]

private theorem uxtl_word32_bytes (x0 x1 x2 x3 : BitVec 8) :
    (0#128 |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (0 * 8) &&& 255#64) <<< (0 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (1 * 8) &&& 255#64) <<< (1 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (2 * 8) &&& 255#64) <<< (2 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (3 * 8) &&& 255#64) <<< (3 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (4 * 8) &&& 255#64) <<< (4 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (5 * 8) &&& 255#64) <<< (5 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (6 * 8) &&& 255#64) <<< (6 * 16) |||
      BitVec.zeroExtend 128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (x3 ++ x2 ++ x1 ++ x0 : BitVec 32)) >>> (7 * 8) &&& 255#64) <<< (7 * 16)) =
    BitVec.zeroExtend 128 x0 |||
    (BitVec.zeroExtend 128 x1 <<< 16) |||
    (BitVec.zeroExtend 128 x2 <<< 32) |||
    (BitVec.zeroExtend 128 x3 <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
    getLsbD_mask8_64, getLsbD_word4, hr, decide_true, Bool.true_and, Bool.false_or,
    Nat.zero_mul, Nat.sub_zero, Nat.zero_add, Nat.not_lt_zero, decide_false, Bool.not_false]
  have hf0 (x : BitVec 8) (k : Nat) (hk : 8 ≤ k) : x.getLsbD k = false :=
    getLsbD_eq_false_of_ge x k hk
  by_cases h8 : r < 8
  · simp only [h8, show r < 16 by omega, show r < 32 by omega, show r < 48 by omega,
      show r < 64 by omega, show r < 80 by omega, show r < 96 by omega, show r < 112 by omega,
      ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false]
  · by_cases h16 : r < 16
    · simp only [h8, h16, hf0 x0 r (by omega), show r < 32 by omega, show r < 48 by omega,
        show r < 64 by omega, show r < 80 by omega, show r < 96 by omega, show r < 112 by omega,
        decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
    · by_cases h24 : r < 24
      · simp only [h8, h16, hf0 x0 r (by omega), show r - 16 < 8 by omega,
          show r - 16 < 128 by omega,
          show ¬(1 * 8 + (r - 1 * 16) < 8) by omega,
          show 1 * 8 + (r - 1 * 16) < 16 by omega,
          show 1 * 8 + (r - 1 * 16) - 8 = r - 16 by omega,
          show 1 * 8 + (r - 1 * 16) < 64 by omega,
          show 1 * 8 + (r - 1 * 16) < 128 by omega,
          show r < 32 by omega, show r < 48 by omega, show r < 64 by omega,
          show r < 80 by omega, show r < 96 by omega, show r < 112 by omega,
          ↓reduceIte, decide_false, decide_true, Bool.not_false, Bool.not_true,
          Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]
      · by_cases h32 : r < 32
        · simp only [h8, h16, hf0 x0 r (by omega), hf0 x1 (r - 16) (by omega),
            show ¬(r - 1 * 16 < 8) by omega,
            show r < 32 by omega, show r < 48 by omega, show r < 64 by omega,
            show r < 80 by omega, show r < 96 by omega, show r < 112 by omega,
            decide_false, decide_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false]
        · by_cases h40 : r < 40
          · simp only [h8, h16, h32, hf0 x0 r (by omega), hf0 x1 (r - 16) (by omega),
              show ¬(r - 1 * 16 < 8) by omega, show r - 2 * 16 < 8 by omega,
              show r - 32 < 128 by omega,
              show ¬(2 * 8 + (r - 2 * 16) < 8) by omega,
              show ¬(2 * 8 + (r - 2 * 16) < 16) by omega,
              show 2 * 8 + (r - 2 * 16) < 24 by omega,
              show 2 * 8 + (r - 2 * 16) - 16 = r - 32 by omega,
              show 2 * 8 + (r - 2 * 16) < 64 by omega,
              show 2 * 8 + (r - 2 * 16) < 128 by omega,
              show r < 48 by omega, show r < 64 by omega, show r < 80 by omega,
              show r < 96 by omega, show r < 112 by omega,
              ↓reduceIte, decide_false, decide_true, Bool.not_false, Bool.not_true,
              Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]
          · by_cases h48 : r < 48
            · simp only [h8, h16, h32, hf0 x0 r (by omega), hf0 x1 (r - 16) (by omega),
                hf0 x2 (r - 32) (by omega),
                show ¬(r - 1 * 16 < 8) by omega, show ¬(r - 2 * 16 < 8) by omega,
                show r < 48 by omega, show r < 64 by omega, show r < 80 by omega,
                show r < 96 by omega, show r < 112 by omega,
                decide_false, decide_true, Bool.not_false, Bool.not_true,
                Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false]
            · by_cases h56 : r < 56
              · simp only [h8, h16, h32, h48, hf0 x0 r (by omega), hf0 x1 (r - 16) (by omega),
                  hf0 x2 (r - 32) (by omega),
                  show ¬(r - 1 * 16 < 8) by omega, show ¬(r - 2 * 16 < 8) by omega,
                  show r - 3 * 16 < 8 by omega, show r - 48 < 128 by omega,
                  show ¬(3 * 8 + (r - 3 * 16) < 8) by omega,
                  show ¬(3 * 8 + (r - 3 * 16) < 16) by omega,
                  show ¬(3 * 8 + (r - 3 * 16) < 24) by omega,
                  show 3 * 8 + (r - 3 * 16) - 24 = r - 48 by omega,
                  show 3 * 8 + (r - 3 * 16) < 64 by omega,
                  show 3 * 8 + (r - 3 * 16) < 128 by omega,
                  show r < 64 by omega, show r < 80 by omega,
                  show r < 96 by omega, show r < 112 by omega,
                  ↓reduceIte, decide_false, decide_true, Bool.not_false, Bool.not_true,
                  Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]
              · have htail (i : Nat) (hi : 4 ≤ i) (k : Nat) :
                    (if i * 8 + k < 8 then x0.getLsbD (i * 8 + k)
                     else if i * 8 + k < 16 then x1.getLsbD (i * 8 + k - 8)
                     else if i * 8 + k < 24 then x2.getLsbD (i * 8 + k - 16)
                     else x3.getLsbD (i * 8 + k - 24)) = false := by
                  simp only [show ¬(i * 8 + k < 8) by omega, show ¬(i * 8 + k < 16) by omega,
                    show ¬(i * 8 + k < 24) by omega, ↓reduceIte, hf0 x3 (i * 8 + k - 24) (by omega)]
                simp only [h8, h16, h32, h48, hf0 x0 r (by omega), hf0 x1 (r - 16) (by omega),
                  hf0 x2 (r - 32) (by omega), hf0 x3 (r - 48) (by omega),
                  show ¬(r - 1 * 16 < 8) by omega, show ¬(r - 2 * 16 < 8) by omega,
                  show ¬(r - 3 * 16 < 8) by omega,
                  htail 4 (by decide), htail 5 (by decide), htail 6 (by decide), htail 7 (by decide),
                  decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

private theorem ushl_cst2b0 (vn : BitVec 128) :
    (zipSimdLanes false 16 vn (BitVec.zeroExtend 128 0x0007000200050008#64) fun a b =>
      if 0 ≤ (BitVec.truncate 8 b).toInt then
        if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
        else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
      else if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
      else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
    (((vn &&& 0xffff#128) <<< 8) &&& 0xffff#128) |||
    (((((vn >>> 16) &&& 0xffff#128) <<< 5) &&& 0xffff#128) <<< 16) |||
    (((((vn >>> 32) &&& 0xffff#128) <<< 2) &&& 0xffff#128) <<< 32) |||
    (((((vn >>> 48) &&& 0xffff#128) <<< 7) &&& 0xffff#128) <<< 48) := by
  dsimp only [zipSimdLanes]
  have hrng : List.range' ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).start
      ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).size
      ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  have hand_idem (y : BitVec 128) : y &&& 65535#128 &&& 65535#128 = y &&& 65535#128 := by
    rw [BitVec.and_assoc, BitVec.and_self]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run]
  rw [show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp (config := { decide := true }) only [↓reduceIte]
  simp only [Nat.zero_mul, Nat.one_mul,
    show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 &&& 65535#128)).toInt.toNat = 8 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> 16 &&& 65535#128)).toInt.toNat = 5 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> 32 &&& 65535#128)).toInt.toNat = 2 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0x0007000200050008#64 >>> 48 &&& 65535#128)).toInt.toNat = 7 from rfl,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, hand_idem]

private theorem ushl_cst2c0 (vn : BitVec 128) :
    (zipSimdLanes false 16 vn (BitVec.zeroExtend 128 0xfffffffafffd0000#64) fun a b =>
      if 0 ≤ (BitVec.truncate 8 b).toInt then
        if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
        else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
      else if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
      else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
    (vn &&& 0xffff#128) |||
    ((((vn >>> 16) &&& 0xffff#128) >>> 3) <<< 16) |||
    ((((vn >>> 32) &&& 0xffff#128) >>> 6) <<< 32) |||
    ((((vn >>> 48) &&& 0xffff#128) >>> 1) <<< 48) := by
  dsimp only [zipSimdLanes]
  have hrng : List.range' ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).start
      ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).size
      ([:(if false = true then 128 else 64) / 16] : Std.Legacy.Range).step = [0, 1, 2, 3] := rfl
  have hand_idem (y : BitVec 128) : y &&& 65535#128 &&& 65535#128 = y &&& 65535#128 := by
    rw [BitVec.and_assoc, BitVec.and_self]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
  simp only [List.forIn_cons, List.forIn_nil, pure, bind, Id.run]
  rw [show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
  simp (config := { decide := true }) only [↓reduceIte]
  have hand_shr (x : BitVec 128) (s : Nat) :
      ((x &&& 65535#128) >>> s) &&& 65535#128 = (x &&& 65535#128) >>> s := by
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask16_128]
    by_cases h16 : r < 16
    · simp [h16]
    · simp [h16, show ¬(s + r < 16) by omega]
  simp only [Nat.zero_mul, Nat.one_mul,
    show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl,
    show (BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 &&& 65535#128)).toInt.toNat = 0 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> 16 &&& 65535#128)).toInt).toNat = 3 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> 32 &&& 65535#128)).toInt).toNat = 6 from rfl,
    show (-(BitVec.truncate 8 (BitVec.zeroExtend 128 0xfffffffafffd0000#64 >>> 48 &&& 65535#128)).toInt).toNat = 1 from rfl,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, hand_idem, hand_shr]

private theorem pack4h_ins3 (a0 a1 a2 a3 a4 : BitVec 8) :
    (BitVec.zeroExtend 128 a0 ||| (BitVec.zeroExtend 128 a1 <<< 16) |||
      (BitVec.zeroExtend 128 a2 <<< 32) ||| (BitVec.zeroExtend 128 a3 <<< 48)) &&&
        340282366920938463444928144833035370495#128 |||
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 a4) &&& 65535#128) <<< 48 =
    BitVec.zeroExtend 128 a0 ||| (BitVec.zeroExtend 128 a1 <<< 16) |||
      (BitVec.zeroExtend 128 a2 <<< 32) ||| (BitVec.zeroExtend 128 a4 <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, getLsbD_mask_not48_63, getLsbD_mask16_128, hr, decide_true, Bool.true_and]
  by_cases h48 : r < 48
  · simp [h48]
  · have ha0 : a0.getLsbD r = false := getLsbD_eq_false_of_ge a0 r (by omega)
    have ha1 : a1.getLsbD (r - 16) = false := getLsbD_eq_false_of_ge a1 (r - 16) (by omega)
    have ha2 : a2.getLsbD (r - 32) = false := getLsbD_eq_false_of_ge a2 (r - 32) (by omega)
    by_cases h64 : r < 64
    · simp [h48, ha0, ha1, ha2, show ¬(64 ≤ r) by omega, show r - 48 < 16 by omega,
        show r - 48 < 64 by omega, show r - 48 < 128 by omega]
    · have ha3 : a3.getLsbD (r - 48) = false := getLsbD_eq_false_of_ge a3 (r - 48) (by omega)
      have ha4 : a4.getLsbD (r - 48) = false := getLsbD_eq_false_of_ge a4 (r - 48) (by omega)
      simp [h48, ha0, ha1, ha2, ha3, ha4]

private theorem ext_pack4h_ins3 (u0 u1 u2 u3 a0 a1 a2 a3 a5 : BitVec 8) :
    BitVec.zeroExtend 128
      (BitVec.truncate 64
        ((BitVec.truncate 64
            (BitVec.zeroExtend 128 u0 ||| (BitVec.zeroExtend 128 u1 <<< 16) |||
              (BitVec.zeroExtend 128 u2 <<< 32) ||| (BitVec.zeroExtend 128 u3 <<< 48)) ++
          BitVec.truncate 64
            (BitVec.zeroExtend 128 a0 ||| (BitVec.zeroExtend 128 a1 <<< 16) |||
              (BitVec.zeroExtend 128 a2 <<< 32) ||| (BitVec.zeroExtend 128 a3 <<< 48))) >>> 16)) &&&
        340282366920938463444928144833035370495#128 |||
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 a5) &&& 65535#128) <<< 48 =
    BitVec.zeroExtend 128 a1 ||| (BitVec.zeroExtend 128 a2 <<< 16) |||
      (BitVec.zeroExtend 128 a3 <<< 32) ||| (BitVec.zeroExtend 128 a5 <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, getLsbD_append64,
    getLsbD_mask_not48_63, getLsbD_mask16_128, hr, decide_true, Bool.true_and]
  by_cases h16 : r < 16
  · have ha0 : a0.getLsbD (16 + r) = false := getLsbD_eq_false_of_ge a0 (16 + r) (by omega)
    simp only [h16, ha0, show r < 48 by omega, show r < 64 by omega, show 16 + r < 64 by omega,
      show 16 + r < 128 by omega, show ¬(16 + r < 16) by omega,
      show 16 + r - 16 = r by omega, show 16 + r < 32 by omega, show 16 + r < 48 by omega,
      show r < 32 by omega, hr, true_or,
      ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false]
  · by_cases h32 : r < 32
    · have ha0 : a0.getLsbD (16 + r) = false := getLsbD_eq_false_of_ge a0 (16 + r) (by omega)
      have ha1r : a1.getLsbD r = false := getLsbD_eq_false_of_ge a1 r (by omega)
      simp only [h16, h32, ha0, ha1r, show r < 48 by omega, show r < 64 by omega,
        show 16 + r < 64 by omega, show 16 + r < 128 by omega,
        show ¬(16 + r < 16) by omega, show ¬(16 + r < 32) by omega,
        show 16 + r - 16 = r by omega, show 16 + r - 32 = r - 16 by omega,
        show r - 16 < 128 by omega, show 16 + r < 48 by omega, hr, true_or,
        ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false]
    · by_cases h48 : r < 48
      · have ha0 : a0.getLsbD (16 + r) = false := getLsbD_eq_false_of_ge a0 (16 + r) (by omega)
        have ha1r : a1.getLsbD r = false := getLsbD_eq_false_of_ge a1 r (by omega)
        have ha2r : a2.getLsbD (r - 16) = false := getLsbD_eq_false_of_ge a2 (r - 16) (by omega)
        simp only [h16, h32, h48, ha0, ha1r, ha2r, show r < 64 by omega,
          show 16 + r < 64 by omega, show 16 + r < 128 by omega,
          show ¬(16 + r < 16) by omega, show ¬(16 + r < 32) by omega, show ¬(16 + r < 48) by omega,
          show 16 + r - 16 = r by omega, show 16 + r - 32 = r - 16 by omega,
          show 16 + r - 48 = r - 32 by omega, show r - 32 < 128 by omega, hr, true_or,
          ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false]
      · by_cases h64 : r < 64
        · have ha1r : a1.getLsbD r = false := getLsbD_eq_false_of_ge a1 r (by omega)
          have ha2r : a2.getLsbD (r - 16) = false := getLsbD_eq_false_of_ge a2 (r - 16) (by omega)
          have ha3r : a3.getLsbD (r - 32) = false := getLsbD_eq_false_of_ge a3 (r - 32) (by omega)
          simp only [h16, h32, h48, ha1r, ha2r, ha3r, show ¬(64 ≤ r) by omega,
            show r - 48 < 16 by omega, show r - 48 < 64 by omega, show r - 48 < 128 by omega,
            false_and, or_false, decide_true, decide_false,
            Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]
        · have ha1r : a1.getLsbD r = false := getLsbD_eq_false_of_ge a1 r (by omega)
          have ha2r : a2.getLsbD (r - 16) = false := getLsbD_eq_false_of_ge a2 (r - 16) (by omega)
          have ha3r : a3.getLsbD (r - 32) = false := getLsbD_eq_false_of_ge a3 (r - 32) (by omega)
          have ha5r : a5.getLsbD (r - 48) = false := getLsbD_eq_false_of_ge a5 (r - 48) (by omega)
          simp [h16, h32, h48, h64, ha1r, ha2r, ha3r, ha5r]

meta partial def collectRhsFullPtsTo (e : Lean.Expr) :
    Lean.MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let c := (← Lean.instantiateMVars e).cleanupAnnotations
  if c.isAppOfArity ``Carbon.sepConj 2 then
    return (← collectRhsFullPtsTo (c.getArg! 0)) ++ (← collectRhsFullPtsTo (c.getArg! 1))
  if c.isAppOfArity ``Carbon.sepExists 2 then
    return (← collectRhsFullPtsTo (c.getArg! 1))
  if let .lam _ _ body _ := c then
    return (← collectRhsFullPtsTo body).filter fun (a, v) => !a.hasLooseBVars && !v.hasLooseBVars
  if c.isAppOfArity ``Carbon.ptsTo 3 then
    if !(c.getArg! 0).hasLooseBVars && !(c.getArg! 2).hasLooseBVars then
      return #[(c.getArg! 0, c.getArg! 2)]
  return #[]

meta partial def rewriteLhsFullPtsTo (e : Lean.Expr)
    (rhsPts : Array (Lean.Expr × Lean.Expr)) :
    Lean.MetaM (Lean.Expr × Lean.Expr × List Lean.MVarId) := do
  let c := (← Lean.instantiateMVars e).cleanupAnnotations
  if c.isAppOfArity ``Carbon.sepConj 2 then
    let a := c.getArg! 0
    let b := c.getArg! 1
    let (a', ha, gs1) ← rewriteLhsFullPtsTo a rhsPts
    let (b', hb, gs2) ← rewriteLhsFullPtsTo b rhsPts
    let eqPrf ← Lean.Meta.mkCongr (← Lean.Meta.mkCongrArg (Lean.mkConst ``Carbon.sepConj) ha) hb
    return (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) a' b', eqPrf, gs1 ++ gs2)
  if c.isAppOfArity ``Carbon.ptsTo 3 then
    let addrL := c.getArg! 0
    let dqL := c.getArg! 1
    let valL := c.getArg! 2
    if (← Lean.Meta.withNewMCtxDepth <| Lean.Meta.isDefEq dqL (Lean.mkConst ``Dfrac.full)) then
      for (addrR, valR) in rhsPts do
        if (← Lean.Meta.withNewMCtxDepth <| Lean.Meta.isDefEq addrL addrR) then
          if valL == valR then
            return (e, ← Lean.Meta.mkEqRefl e, [])
          let eqTy ← Lean.Meta.mkEq valL valR
          let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar eqTy
          let ptsFn := Lean.mkApp2 (Lean.mkConst ``Carbon.ptsTo) addrL dqL
          let eqPrf ← Lean.Meta.mkCongrArg ptsFn m
          return (Lean.mkApp ptsFn valR, eqPrf, [m.mvarId!])
  return (e, ← Lean.Meta.mkEqRefl e, [])

local elab "equate_reaches_ptsTo" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let gTy := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  unless gTy.isAppOfArity ``Carbon.Reaches 4 do
    Lean.Meta.throwTacticEx `equate_reaches_ptsTo g "expected `Reaches onExit pc P post` goal"
  let onExit := gTy.getArg! 0
  let pc := gTy.getArg! 1
  let lhs := gTy.getArg! 2
  let post := gTy.getArg! 3
  let rhsPts ← collectRhsFullPtsTo post
  let (lhs', hEq, valGoals) ← rewriteLhsFullPtsTo lhs rhsPts
  let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
    (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc lhs' post)
  let hEnt := Lean.mkApp3 (Lean.mkConst ``Carbon.Entails.of_eq) lhs lhs' hEq
  g.assign (Lean.mkApp7 (Lean.mkConst ``Carbon.Reaches.mono_pre) onExit pc lhs lhs' post hEnt mNext)
  Lean.Elab.Tactic.replaceMainGoal (mNext.mvarId! :: valGoals)

private theorem deser11_lane4 (a b : BitVec 8) :
    leBytes16
      (BitVec.truncate 16
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 4)) &&&
                ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) <<< 4) |||
              (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) <<< 4)))) =
    leBytes16 (BitVec.zeroExtend 16 (a >>> 4) ||| BitVec.zeroExtend 16 (b &&& 127#8) <<< 4) := by
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser11_lane5 (a b c : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b <<< 1)) &&&
            ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1) <<< 9) |||
          (BitVec.zeroExtend 64 c &&& BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1)) <<< 9)))) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a >>> 7))))) =
    leBytes16 (BitVec.zeroExtend 16 (a >>> 7) ||| BitVec.zeroExtend 16 b <<< 1 |||
      BitVec.zeroExtend 16 (c &&& 3#8) <<< 9) := by
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser11_lane7 (a b : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 5)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b <<< 3))))) =
    leBytes16 (BitVec.zeroExtend 16 (a >>> 5) ||| BitVec.zeroExtend 16 b <<< 3) := by
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem getLsbD_mask_not32_47 (k : Nat) :
    (340282366920938463463374325961086468095#128).getLsbD k =
      decide (k < 32 ∨ (48 ≤ k ∧ k < 128)) := by
  by_cases hk : k < 128
  · have hfin : ∀ j : Fin 128,
        (340282366920938463463374325961086468095#128).getLsbD j.val =
          decide (j.val < 32 ∨ (48 ≤ j.val ∧ j.val < 128)) := by decide
    exact hfin ⟨k, hk⟩
  · rw [getLsbD_eq_false_of_ge _ _ (by omega)]; simp [show ¬ (k < 32) by omega, hk]

private theorem getLsbD_ofNat_decide (w m k : Nat) :
    (BitVec.ofNat w m).getLsbD k = decide (k < w ∧ Nat.testBit m k = true) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hk : k < w <;> cases Nat.testBit m k <;> simp [hk]

private theorem getLsbD_byte_of_ge (x : BitVec 8) (k : Nat) (hk : 8 ≤ k) :
    x.getLsbD k = false :=
  getLsbD_eq_false_of_ge x k hk

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem deser11_simd_pack4 (b0 b1 b2 b3 b4 b5 : BitVec 8) :
    let u0 := BitVec.zeroExtend 128 b0 ||| BitVec.zeroExtend 128 b1 <<< 16 |||
      BitVec.zeroExtend 128 b2 <<< 32 ||| BitVec.zeroExtend 128 b4 <<< 48
    let u1 := BitVec.zeroExtend 128 b1 ||| BitVec.zeroExtend 128 b2 <<< 16 |||
      BitVec.zeroExtend 128 b3 <<< 32 ||| BitVec.zeroExtend 128 b5 <<< 48
    let s1 := ((u1 &&& 65535#128) <<< 8 &&& 65535#128) |||
      (((u1 >>> 16 &&& 65535#128) <<< 5 &&& 65535#128) <<< 16) |||
      (((u1 >>> 32 &&& 65535#128) <<< 2 &&& 65535#128) <<< 32) |||
      (((u1 >>> 48 &&& 65535#128) <<< 7 &&& 65535#128) <<< 48)
    let m0 := BitVec.zeroExtend 128 (BitVec.truncate 64 u0) &&& 71777214294589695#128
    let s0 := (m0 &&& 65535#128) ||| (((m0 >>> 16 &&& 65535#128) >>> 3) <<< 16) |||
      (((m0 >>> 32 &&& 65535#128) >>> 6) <<< 32) ||| (((m0 >>> 48 &&& 65535#128) >>> 1) <<< 48)
    let c6 := ((BitVec.zeroExtend 128 0x0780000007e00700#64 |||
        BitVec.zeroExtend 128 0x0780000007e00700#64) &&&
        340282366920938463463374325961086468095#128) |||
      ((BitVec.zeroExtend 128 (BitVec.zeroExtend 64
        (BitVec.truncate 32 ((BitVec.zeroExtend 64 b4 &&& 1#64) <<< 10))) &&& 65535#128) <<< 32)
    leBytes64 (BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.truncate 64 (s1 &&& BitVec.zeroExtend 128 0x0780000007e00700#64)) &&&
          340282366920938463463374325961086468095#128 |||
        ((BitVec.zeroExtend 128 (BitVec.truncate 64 (s1 ||| c6)) >>> (2 * 16) &&& 65535#128) <<< 32)) ||| s0)) =
    leBytes16 (BitVec.zeroExtend 16 b0 ||| BitVec.zeroExtend 16 (b1 &&& 7#8) <<< 8) ++
      (leBytes16 (BitVec.zeroExtend 16 (b1 >>> 3) ||| BitVec.zeroExtend 16 (b2 &&& 63#8) <<< 5) ++
        (leBytes16 (BitVec.zeroExtend 16 (b2 >>> 6) ||| BitVec.zeroExtend 16 b3 <<< 2 |||
          BitVec.zeroExtend 16 (b4 &&& 1#8) <<< 10) ++
          leBytes16 (BitVec.zeroExtend 16 (b4 >>> 1) ||| BitVec.zeroExtend 16 (b5 &&& 15#8) <<< 7))) := by
  dsimp only
  refine leBytes64_eq_leBytes16x4 ?_ ?_ ?_ ?_
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      getLsbD_mask16_128, getLsbD_mask_not48_63, getLsbD_mask_not32_47,
      getLsbD_mask_bic4h, getLsbD_mask_cst2b8, getLsbD_mask8_64, BitVec.getLsbD_zero]
    simp only [getLsbD_ofNat_decide]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp +decide only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff,
        Nat.reduceMul, getLsbD_byte_of_ge, ↓reduceIte, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false]
    | _ + 16, _ => omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem deserialize11_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id)
      (Deserialize11Ctx pl)
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [deserialize11Spec, deserialize11Out, deserialize11Half]
  simp only [List.append_assoc]
  have hpure :
      (Deserialize11Ctx pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 16 ∗
        (⌜22 ≤ rb.x1.toNat⌝ ∗
          ptsTo rb.x0 dq
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
             b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
          ptsToUninit rb.x8 32)) =
      (⌜22 ≤ rb.x1.toNat⌝ ∗
        (ptsToUninit rb.x8 32 ∗
          (Deserialize11Ctx pl ∗
            regsOwn rb ∗
            StackBelow rb.sp 16 ∗
            ptsTo rb.x0 dq
              [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
               b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]))) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun hx1 => ?_
  refine Carbon.Reaches_ptsToUninit_va_bound (by omega) fun hx8 => ?_
  rw [ptsToUninit_32_split_deser11 rb.x8]
  simp only [← List.append_assoc, ptsTo_32_split_deser11]
  dsimp only [Deserialize11Ctx]
  sym_stack_alloc 16
  sym_steps
  sym_branch hbr1
  · exfalso; simp [BitVec.le_def] at hbr1; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.le_def] at hbr2; omega
    · sym_chunk_steps (chunk := 12) to 0x90
      refine step_atom_bic4h_v1
        (atom := rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom)
        (off := 144) (Carbon.Entails.refl _) (hcont := ?_)
      dsimp only
      refine step_atom_bic4h_v0
        (atom := rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom)
        (off := 148) (Carbon.Entails.refl _) (hcont := ?_)
      dsimp only
      rw [show BitVec.ofNat 64 (148 + 4) = 152#64 from rfl]
      sym_chunk_steps (chunk := 12) to 0x158
      sym_stack_free
      equate_reaches_ptsTo
      · sym_ret
      all_goals
        clear hpure hx1 hx8 hsp_bound hbr1 hbr2 _hsp rb pl onExit dq
        first
        | (simp +zetaDelta only [deser11_lane4, deser11_lane5, deser11_lane7]; done)
        | (congr 1
           try simp +zetaDelta only [shift1_1, shift1_2, shift1_5, shift1_7]
           clear * -
           apply BitVec.eq_of_getLsbD_eq
           intro r hr
           rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
             first | omega | simp)
        | (have hrng8 : List.range' ([0:8] : Std.Legacy.Range).start
               ([0:8] : Std.Legacy.Range).size ([0:8] : Std.Legacy.Range).step =
               [0, 1, 2, 3, 4, 5, 6, 7] := rfl
           simp +zetaDelta only [cst2b0_word64, cst2b8_word64, cst2c0_word64,
             Carbon.Pure.readSlice, List.drop_succ_cons, List.drop_zero,
             List.take_succ_cons, List.take_zero, word32OfBytesLE,
             List.getD_cons_zero, List.getD_cons_succ, BitVec.shiftLeft_zero,
             Std.Legacy.Range.forIn_eq_forIn_range', hrng8,
             List.forIn_cons, List.forIn_nil, pure, bind, Id.run,
             uxtl_word32_bytes, pack4h_ins3, ext_pack4h_ins3, ushl_cst2b0, ushl_cst2c0,
             shift1_1, List.append_assoc, getSimdLane,
             show (1#128 <<< 16 - 1#128) = 65535#128 from rfl]
           exact deser11_simd_pack4 _ _ _ _ _ _)

theorem deserialize11_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [Carbon.SepPersistent ctx]
    (hctx : ctx ⊢ Deserialize11Ctx pl)
    (hsym : pl.symAddr deserialize11Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom.id := by decide)
    (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
     b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize11Sym) ctx
      (deserialize11Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx
    (deserialize11_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)

end LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
