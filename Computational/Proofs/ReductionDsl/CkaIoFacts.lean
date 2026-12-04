/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoCapTables -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRNG.CostedTables -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size

/-!
# `IoHonest` facts for the generic CKA / PRF-PRNG / FS-AEAD (`ckaSig`) tables

`ckaSig` assigns size `1` to every sort, so the unit profile (`cf = 1`, `dg = 1`) certifies its
caps. This file proves `SigIoCapSound`, `OpsNoTbl` for `ckaOps`, and the `IoHonest` facts for
`ckaOps` with `ckaIface`, `prngIface`, and `fsaeadHeaderAdIface` against `ckaSMCodecDF`. The DF
codec carries a `.tbl` node (charged `0`), which the polynomial certificate absorbs.
-/

public section

namespace ReductionDsl

open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG

section Cka

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

theorem ckaSig_ioCapSound (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    SigIoCapSound (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) := by
  intro b x W h
  change 1 ≤ W at h
  change 1 + 1 ≤ W + 1
  omega

theorem ckaSig_ioPoly (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    SigIoPoly (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (fun _ => 1) (fun _ => 1) := by
  intro b W
  change W + 1 ≤ 1 * (W + 1) ^ 1
  simp

variable (ckaInitA : KC → Γ) (ckaInitB : KC → Γ) (ckaSend : Γ → CCoins → Γ × T × I)
  (ckaReceive : Γ → T → Γ × I) (prngInit : KR → RSt) (prngUp : RSt → I → RSt × K)
  (fsInitSender : K → SS) (fsInitReceiver : K → RS)
  (fsSend : SS → SM.Construction.Header T → M → SS × E)
  (fsReceive : RS → SM.Construction.Header T → E → Option (RS × ℕ × M))
  (eqT : T → T → Bool) (eqI : I → I → Bool) (eqM : M → M → Bool) (eqE : E → E → Bool)
  (lam : I) (defaultE : E)

theorem ckaOps_ioPoly :
    OpsIoPoly (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) (fun _ => 1) (fun _ => 1)
      682 := by
  intro o
  cases o with
  | fsReceive B =>
    have := one_le_bits B
    simp only [Ty.ioCoef, Ty.ioDeg]
    omega
  | _ => simp [Ty.ioCoef, Ty.ioDeg]

theorem ckaOps_noTbl :
    OpsNoTbl (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) := by
  intro o
  cases o <;> exact ⟨rfl, rfl⟩

variable (sampKR : ProbComp KR) (sampKC : ProbComp KC) (sampCCoins : ProbComp CCoins)
  (sampI : ProbComp I) (sampK : ProbComp K)

theorem ckaSamplers_ioPoly
    (s : (ckaSamplers (Γ := Γ) (T := T) (RSt := RSt) (SS := SS) (RS := RS) (M := M) (E := E)
      sampKR sampKC sampCCoins sampI sampK).Samp) :
    let X := ckaSamplers (Γ := Γ) (T := T) (RSt := RSt) (SS := SS) (RS := RS) (M := M) (E := E)
      sampKR sampKC sampCCoins sampI sampK
    (X.sDom s).ioDeg (fun _ => 1) ≤ 4 ∧ (X.sTy s).ioDeg (fun _ => 1) ≤ 4 ∧
      (X.sDom s).ioCoef (fun _ => 1) + (X.sTy s).ioCoef (fun _ => 1) ≤ 682 * (X.sCost s + 2) := by
  cases s <;> simp [Ty.ioCoef, Ty.ioDeg]

theorem ckaIface_ioPoly :
    IfaceIoPoly (ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI
      sampK) (fun _ => 1) (fun _ => 1) 682 := by
  refine ⟨fun g => ?_, ckaSamplers_ioPoly sampKR sampKC sampCCoins sampI sampK⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg]

theorem prngIface_ioPoly :
    IfaceIoPoly (prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI
      sampK) (fun _ => 1) (fun _ => 1) 682 := by
  refine ⟨fun g => ?_, ckaSamplers_ioPoly sampKR sampKC sampCCoins sampI sampK⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg]

theorem fsaeadHeaderAdIface_ioPoly :
    IfaceIoPoly (fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins
      sampI sampK) (fun _ => 1) (fun _ => 1) 682 := by
  refine ⟨fun g => ?_, ckaSamplers_ioPoly sampKR sampKC sampCCoins sampI sampK⟩
  cases g <;> simp [Ty.ioCoef, Ty.ioDeg]

theorem ckaSMCodecDF_ioPoly (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    CodecIoPoly (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) (fun _ => 1) (fun _ => 1)
      682 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ty.ioCoef, Ty.ioDeg]

/-- Honest-time table hypothesis for `redCKAAuthDF*PaperProg`. -/
theorem ckaIface_ckaDF_ioHonest :
    IoHonest (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) :=
  IoHonest.of_poly (ckaSig_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)
    (ckaOps_ioPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (ckaIface_ioPoly sampKR sampKC sampCCoins sampI sampK)
    (ckaSMCodecDF_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)

/-- Honest-time table hypothesis for `redPRNGAuthDF*PaperProg`. -/
theorem prngIface_ckaDF_ioHonest :
    IoHonest (prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) :=
  IoHonest.of_poly (ckaSig_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)
    (ckaOps_ioPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (prngIface_ioPoly sampKR sampKC sampCCoins sampI sampK)
    (ckaSMCodecDF_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)

/-- Honest-time table hypothesis for `redFSAuthDF*PaperProg`. -/
theorem fsaeadHeaderAdIface_ckaDF_ioHonest :
    IoHonest (prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI
        sampK)
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) :=
  IoHonest.of_poly (ckaSig_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)
    (ckaOps_ioPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fsaeadHeaderAdIface_ioPoly sampKR sampKC sampCCoins sampI sampK)
    (ckaSMCodecDF_ioPoly _ _ _ _ _ _ _ _ _ _ _ _)

end Cka

end ReductionDsl
