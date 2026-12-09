/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Spec.SortCodec  -- proof-setup: allow-public-import instSigCodecAtomic appears in aEnc

/-! # Native layouts of the PQ primitive answer types (`NativeDes`) -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)
open ReductionDsl (Sig Ty SigCodec AtomicSort atomicSig PTag)

namespace Computational.Proofs.WordRAM.Native.PqLay

open Computational.Proofs.WordRAM.Native.Layout (Lay Frame layEnc LayOK encList)
open Computational.Proofs.WordRAM.Native.DesCost (layK layWB)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def aEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool :=
  fun b v => (SigCodec.codec (S := atomicSig ℓ Pt) b).encode v

@[expose] def pbLay (w : ℕ+) : Lay (S := atomicSig ℓ Pt) (.base (AtomicSort.pbytes w)) :=
  Lay.base (S := atomicSig ℓ Pt) (AtomicSort.pbytes w) (.listFixed 8)

theorem uint8_encode_length (a : UInt8) : (BitCodec.encode a).length = 8 := List.length_ofFn

private theorem bytes_encode_eq : ∀ x : List UInt8, BitCodec.encode x = encList id (x.map BitCodec.encode)
  | [] => rfl
  | a :: l => congrArg (fun tl => true :: (BitCodec.encode a ++ tl)) (bytes_encode_eq l)

theorem bytes_encode_length : ∀ x : List UInt8, (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: l => by
      have ih := bytes_encode_length l; have ha := uint8_encode_length a
      change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
      simp only [List.length_cons, List.length_append, ih, ha]; ring

theorem pb_aEnc (w : ℕ+) (x : List UInt8) : aEnc ℓ Pt (AtomicSort.pbytes w) x = BitCodec.encode x := rfl

theorem pb_encode_length (w : ℕ+) (x : List UInt8) :
    (aEnc ℓ Pt (AtomicSort.pbytes w) x).length = 9 * x.length + 1 := bytes_encode_length x

theorem pb_layOK (w : ℕ+) (x : List UInt8) : LayOK (aEnc ℓ Pt) (pbLay (ℓ := ℓ) (Pt := Pt) w) x := by
  simp only [pbLay, LayOK]
  exact ⟨x.map BitCodec.encode, fun _ hc => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc; exact uint8_encode_length a,
    bytes_encode_eq x⟩

section OptEq
variable {S : Sig} (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (L : Lay t)

theorem layOK_opt_all (h : ∀ a, LayOK enc L a) : ∀ v, LayOK enc (.opt L) v
  | none => by simp only [LayOK]
  | some a => by simp only [LayOK]; exact h a

theorem layEnc_opt_codec (c : BitCodec t.denote) (h : ∀ a, layEnc enc L a = c.encode a) :
    ∀ v, layEnc enc (.opt L) v = (@MainSecurity.instBitCodecOption _ c).encode v
  | none => by simp only [layEnc]; rfl
  | some a => by simp only [layEnc, h]; rfl
end OptEq

@[expose] def ptagLay : (t : PTag) → Lay (S := atomicSig ℓ Pt) (PTag.cod t)
  | .x25519 | .x25519Base | .pow8 | .sigPkGen => pbLay 32
  | .isCanonical | .sigVerify _ => .bool
  | .sigSign _ => pbLay 64
  | .kemKeyGen => .prod (pbLay 1568) (pbLay 3168)
  | .kemEncaps => .opt (.prod (pbLay 32) (pbLay 1568))
  | .kemDecaps => .opt (pbLay 32)
  | .hkdfDerive96 _ => .prod (pbLay 32) (.prod (pbLay 32) (pbLay 32))

@[expose] def ptagK : PTag → Nat
  | .isCanonical | .sigVerify _ => 25
  | .kemKeyGen => 2 * 147 + 12
  | .kemEncaps => 2 * 147 + 12 + 35
  | .kemDecaps => 147 + 35
  | .hkdfDerive96 _ => 3 * 147 + 24
  | _ => 147

omit [BitCodec Pt] in
theorem ptagLay_layK (t : PTag) : layK (ptagLay (ℓ := ℓ) (Pt := Pt) t) = ptagK t := by cases t <;> rfl

omit [BitCodec Pt] in
theorem ptagLay_layWB (t : PTag) : layWB (ptagLay (ℓ := ℓ) (Pt := Pt) t) = 0 := by cases t <;> rfl

theorem ptagLay_layOK (t : PTag) (v : (PTag.cod (ℓ := ℓ) (Pt := Pt) t).denote) :
    LayOK (aEnc ℓ Pt) (ptagLay t) v := by
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact pb_layOK _ v
  | isCanonical | sigVerify _ => simp only [ptagLay, LayOK]
  | kemKeyGen => simp only [ptagLay, LayOK]; exact ⟨pb_layOK _ v.1, pb_layOK _ v.2⟩
  | kemEncaps => exact layOK_opt_all _ _ (fun a => by simp only [LayOK]; exact ⟨pb_layOK _ a.1, pb_layOK _ a.2⟩) v
  | kemDecaps => exact layOK_opt_all _ _ (pb_layOK _) v
  | hkdfDerive96 _ => simp only [ptagLay, LayOK]; exact ⟨pb_layOK _ v.1, pb_layOK _ v.2.1, pb_layOK _ v.2.2⟩

@[expose, instance_reducible] def ptagCodec : (t : PTag) → BitCodec (PTag.cod (ℓ := ℓ) (Pt := Pt) t).denote
  | .x25519 | .x25519Base | .pow8 | .sigPkGen | .sigSign _ => inferInstanceAs (BitCodec (List UInt8))
  | .isCanonical | .sigVerify _ => inferInstanceAs (BitCodec Bool)
  | .kemKeyGen => inferInstanceAs (BitCodec (List UInt8 × List UInt8))
  | .kemEncaps => inferInstanceAs (BitCodec (Option (List UInt8 × List UInt8)))
  | .kemDecaps => inferInstanceAs (BitCodec (Option (List UInt8)))
  | .hkdfDerive96 _ => inferInstanceAs (BitCodec (List UInt8 × (List UInt8 × List UInt8)))

theorem ptagLay_layEnc (t : PTag) (v : (PTag.cod (ℓ := ℓ) (Pt := Pt) t).denote) :
    layEnc (aEnc ℓ Pt) (ptagLay t) v = (ptagCodec t).encode v := by
  cases t with
  | kemEncaps | kemDecaps => exact layEnc_opt_codec _ _ inferInstance (fun _ => by simp only [pbLay, layEnc]; rfl) v
  | _ => simp only [ptagLay, pbLay, layEnc]; rfl

theorem ptagLay_layEnc_hkdf (w : ℕ+) (a b c : List UInt8) :
    layEnc (aEnc ℓ Pt) (ptagLay (.hkdfDerive96 w)) ((a, b, c) : List UInt8 × List UInt8 × List UInt8) =
      BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c := by
  simp only [ptagLay, pbLay, layEnc, List.append_assoc]; rfl

end Computational.Proofs.WordRAM.Native.PqLay
