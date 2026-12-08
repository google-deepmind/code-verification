/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_pub, fsWF_slot, sessionClassesAbs appear in public theorem signatures

/-!
# Challenge-Query `XQ` Bound for the `pubRed` 1-Stage FS Simulation (`Session/FsSimPubXQ`, C6B)

**Not trusted.** Standalone arithmetic on the `fsaeadPubQC` query code used by the `pubRed`
instance of `FsInstAdv1SimRW`: the per-tag `layK` of the answer layout is `≤ 4000`, the flat
challenge serializer constant is `≤ 1024`, and hence the per-query extra time is
`XQ ≤ 97 * |bits| + 4002 * fsPubAnsCap ℓ q g₀ + w + 2 ^ 13`. That fits under
`fsPubXMax ℓ n q`: the tightest case is `.cr`, where `4002 * 2 ^ 25 < 2 ^ 37`.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey)
open MainSecurity (BitCodec)
open ReductionDsl (FSAEADTag Ty atomicSig fsaeadPubTargetIface)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst fsaeadPubChalSer regQ_ge13)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsPubAnsCap fsaeadPubQC)

namespace Computational.Proofs.WordRAM.Session.FsSimPubXQ

/-- Structural `layK` of an admissible `sLayPt` (copy of the private `Fig8PhaseCodecs` helper). -/
@[expose] def pubSLayPtK {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => pubSLayPtK t + 35
  | .prod t u => pubSLayPtK t + pubSLayPtK u + 12
  | .sum t u => pubSLayPtK t + pubSLayPtK u + 38
  | .list t => pubSLayPtK t + 47
  | .tbl _ => 0

theorem layK_sLayPt_eq_pubK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layK (sLayPt ℓ Pt t h) = pubSLayPtK t
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => by simp [sLayPt, layK, pubSLayPtK]
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD, layK,
          Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, pubSLayPtK]
  | .opt t, h, ha | .list t, h, ha => by
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h ha]
  | .prod t u, h, ha | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h.1 h1,
        layK_sLayPt_eq_pubK u h.2 h2]
  | .tbl _, h, _ => h.elim

theorem pubLayK_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (g₀ : FSAEADTag) :
    layK (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) ≤ 4000 := by
  rw [layK_sLayPt_eq_pubK _ _ (fsaeadPubCod_adm g₀)]
  cases g₀ <;> simp [pubSLayPtK]

theorem pubFlatC_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (g₀ : FSAEADTag) :
    flatTimeConst ((fsaeadPubTargetIface ℓ Pt).dom g₀) [] ≤ 1024 := by
  cases g₀ <;> exact Nat.le_of_ble_eq_true rfl

theorem pubQC_XQ_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (C : Crypto)
    (encT : Pt → PublicKey) (g₀ : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g₀).denote) :
    (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ (.inl (.inr (.inr g₀))) x ≤
      97 * ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
        4002 * fsPubAnsCap ℓ q g₀ + w + 2 ^ 13 := by
  have ht := Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le
    (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([true] ++ Computational.Proofs.WordRAM.Native.SessQuerySer.fsaeadChalPrefix g₀)
    ((fsaeadPubTargetIface ℓ Pt).dom g₀)
    (Computational.Proofs.WordRAM.Native.SessQuerySer.fsaeadPubDom_tyFlat g₀) x
  have h2 := pubFlatC_le (ℓ := ℓ) (Pt := Pt) g₀
  have hlk := pubLayK_le (ℓ := ℓ) (Pt := Pt) g₀
  have hm := Nat.mul_le_mul_right (fsPubAnsCap ℓ q g₀ + 1) (Nat.add_le_add_right hlk 1)
  change 2 * (5 + (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x + 5) +
      (((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
        fsPubAnsCap ℓ q g₀) + 4 +
      ((layK (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) + 1) *
          (fsPubAnsCap ℓ q g₀ + 1) + w + 16) + 12 ≤ _
  change (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
    48 * ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length + _ at ht
  omega

end Computational.Proofs.WordRAM.Session.FsSimPubXQ
