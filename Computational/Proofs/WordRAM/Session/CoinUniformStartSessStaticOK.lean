/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynUniformStartRed appears in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynOuterCoinCompiledTight and dynOuterCoinParamsTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps
import Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction bits)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartRedHaltedReal size_uniformStartHaltedFinishE_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (r1OracleStepTrackC_size_le)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynUniformStartRed)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynOuterCoinCompiledTight
  dynOuterCoinParamsTight)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (sessCoinBaseQueryCodeTight_clamp_queryL
  sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK (epoch0_desLen_rIn_le
  spkCoin_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (dynUniformStartRed_capOps)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)

/-!
# `SessStaticOK` for the uniform-start coin reduction (`Session/CoinUniformStartSessStaticOK`)

**Not trusted.** Static code caps for

  `compileSessCoinBase w (mkSpkSessCoinParamsTight … R) R`, `R = dynUniformStartRed …` (`#22`),

via H-C's generic `SpkEpoch0SessStaticOK.spkCoin_sessStaticOK_of`.

* `dynUniformStartRed_size_le_tight`: `size ≤ 1800000` (the generic lemma needs `≤ 7758016`);
* `dynUniformStartRed_sessStaticOK`: the closed instance on
  `(dynOuterCoinCompiledTight …).uniformStartRed`, with `RedOps` from
  `SpkOuterCoinCapRedOps.dynUniformStartRed_capOps`, the `dynInTy (.prod BV256 BV256)` deserializer
  bound `SpkEpoch0SessStaticOK.epoch0_desLen_rIn_le`, and `QueryW` / `QueryL` from
  `SessCoinQueryCaps`;
* `uniformStart_sessStaticOK`: the same statement in `compileSessCoinBase w
  (dynOuterCoinParamsTight …).uniformStartRed (dynUniformStartRed …)` form.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK

/-- Tight syntactic size of `dynUniformStartRed`: `size ≤ 1800000`. -/
theorem dynUniformStartRed_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).size ≤ 1800000 := by
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have h0 : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_uniformStartRed]
    unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hI : R₀.init.size ≤ 5200 := by
    rw [h0]; dsimp only [uniformStartRedHaltedReal]
    exact Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC_size_le
      (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) defaultIdKey defaultIdKey
  have hH : R₀.handle.size ≤ 1650000 + 160 * 76 + 76 + 50 * 2 + 20 * 76 + 10 * 76 := by
    rw [h0]; dsimp only [uniformStartRedHaltedReal]
    have := r1OracleStepTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) (qepClamp qep q)
    have hb3 : bits (2 + 1) = 2 := by decide
    omega
  have hF : R₀.finish.size ≤ 501 := by
    rw [h0]; dsimp only [uniformStartRedHaltedReal, Comp.size]
    have := size_uniformStartHaltedFinishE_le C K Dh encPt encT decT lam ℓ
    omega
  have hR₀ : R₀.size = R₀.init.size + R₀.handle.size + R₀.finish.size := rfl
  dsimp only [dynUniformStartRed]
  dsimp only [R₀] at hSz hI hH hF hR₀
  omega

/-- **`SessStaticOK` for the outer-coin uniform-start reduction**
`(dynOuterCoinCompiledTight …).uniformStartRed` (unconditional; `QueryW` / `QueryL` discharged by
`SessCoinQueryCaps`). -/
theorem dynUniformStartRed_sessStaticOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  exact spkCoin_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (dynUniformStartRed_capOps C K Dh encPt encT decT lam qep q)
    ((dynUniformStartRed_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans (by decide))
    (epoch0_desLen_rIn_le hw0)
    (sessCoinBaseQueryCodeTight_clamp_queryW hw0 (by have := hWin.2; omega) (by omega)
      (by omega) (by omega) (by omega))
    (sessCoinBaseQueryCodeTight_clamp_queryL hw0 le_rfl)

end Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
