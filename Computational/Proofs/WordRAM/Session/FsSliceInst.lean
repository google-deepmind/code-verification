/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsPubPadA/fsSlotPadA/fsSaltPadA/fsWirePadA/fsCoinPadA and RedGenOK theorems appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import FsSlice, RAMWordWindow, and sessionClassesAbs appear in public signatures
import Computational.Proofs.WordRAM.Native.SessLayPt

/-!
# Session-Width Specialization and `LinkSlices.FsSlice` Assembly (`Session/FsSliceInst`, SC2)

**Not trusted.** Bridges `FsCodeDefs` + `FsSimW` + `FsSimBase` to `LinkSlices.FsSlice`:

1. **Unconditional `Fits w` discharges for all 4 FS answer-cap families (`§1`)**:
   * `fits_fsSlotAnsCap`, `fits_fsPubAnsCap`, `fits_fsWireAnsCap`, and `fits_fsPrimAnsCap` proved
     under the exact `LinkSlices.FsSlice` width/parameter hypotheses (`RAMWordWindow w`,
     `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`, and
     `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`) via
     `LinkSlices.sessQueryMaxSlot_fits_headroom48` (satisfiable in both `w = 64` and unbounded `n`).
2. **Session-width `RedGenOK1 35` / `RedGenOK 35` across all 9 `fsCompileCodeInst` fields (`§2`)**:
   * Discharges `ptBitsOf_spec hPtF` and all 4 answer-cap `Fits w` hypotheses across `pubRed`,
     `slotSaltRed`, `slotWireRed`, `lSaltRed`, `lWireRed`, `prgRedZero`, `prgRedAuth`, `multiRed`,
     and `multiRedAuth`.
3. **`LinkSlices.FsSlice` constructor (`fsSliceOfResidual`, `§3`)**:
   * Supplies the closed concrete `fsCompileCodeInst`, `fsWF_pub`, and `fsWF_slot` fields and
     packages the remaining run-local simulation (`FsSimResidual`) and congruence
     (`FsCongrResidual`) obligations as plainly named hypotheses (`std3` axioms only).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsPubG SaltPrfG SessPrimArgs SlotG WireG fsQ
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (FSAEADTag OTCCATag)
open SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsPrimAnsCap fsPubAnsCap
  fsSlotAnsCap fsWF_pub fsWF_slot fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsReSamp (compileFsRAMRedsR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR
  saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR fsCoinPadA
  fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA lSaltRed_gen lWireRed_gen multiRedAuth_gen multiRed_gen
  padDomCodec padPairCodec prgRedAuth_gen prgRedZero_gen pubRed_gen slotSaltRed_gen slotWireRed_gen)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstSimRW)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (FsSlice sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (FsCongrW WFits wireGameFit)

namespace Computational.Proofs.WordRAM.Session.FsSliceInst

/-! ## 1. Unconditional `Fits w` discharges for all 4 FS answer-cap families -/

private theorem head_fits {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw0 : 1 ≤ 1024 * w := by have := hWin.1; omega
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hw0) h48

theorem fits_fsSlotAnsCap {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : OTCCATag) :
    Fits w (fsSlotAnsCap ℓ g₀) := by
  have hH := head_fits hWin hℓ hW
  cases g₀ <;> exact fits_mono hH (by dsimp only [fsSlotAnsCap]; omega)

theorem fits_fsPubAnsCap {ℓ w q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (g₀ : FSAEADTag) :
    Fits w (fsPubAnsCap ℓ q g₀) := by
  have hw64 : 64 ≤ w := hWin.1
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw64
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  cases g₀
  · exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow
  · exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow
  · exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow
  · refine lt_of_lt_of_le ?_ hpow
    dsimp only [fsPubAnsCap]
    omega
  · exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow
  · exact lt_of_lt_of_le (by dsimp only [fsPubAnsCap]; omega) hpow

theorem fits_fsWireAnsCap {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : OTCCATag) :
    Fits w (fsWireAnsCap ℓ n g₀) := by
  have hH := head_fits hWin hℓ hW
  cases g₀ <;> exact fits_mono hH (by dsimp only [fsWireAnsCap]; omega)

theorem fits_fsPrimAnsCap {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (sOp : SessOp) :
    Fits w (fsPrimAnsCap ℓ n sOp) := by
  have hH := head_fits hWin hℓ hW
  rcases sOp with symOp | _ | _ | _ | _ | _ | _
  · cases symOp <;> exact fits_mono hH (by dsimp only [fsPrimAnsCap]; omega)
  all_goals exact fits_mono hH (by dsimp only [fsPrimAnsCap]; omega)

/-! ## 2. Session-width `RedGenOK1 35` / `RedGenOK 35` across all 9 `fsCompileCodeInst` fields -/

theorem pubRed_gen_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed)) :=
  pubRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2
    (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsPubAnsCap hWin hℓ hq32)

theorem slotSaltRed_gen_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotSaltRed m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotSaltRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).slotSaltRed m))) :=
  slotSaltRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) m

theorem slotWireRed_gen_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).slotWireRed m))) :=
  slotWireRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) m

theorem lSaltRed_gen_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.EC
      (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).lSaltRed)) :=
  lSaltRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW)

theorem lWireRed_gen_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lWireRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lWireRed.EC
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).lWireRed)) :=
  lWireRed_gen C idA idB encT (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hPtL
    (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsWireAnsCap hWin hℓ hW)

/-- Named residual simulation obligation for `fsCompileCodeInst` at `fsWF_pub` / `fsWF_slot`
(after `FsCodeDefs` code bundles, `FsSimW` wire surjections & `hY` query-cap discharges, and
`FsSimBase` query/phase codecs + `RedGenOK` across all 9 reductions). -/
@[expose] def FsSimResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := fsWF_pub Pt ℓ w q
            slot := fsWF_slot Pt ℓ w
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        FsInstSimRW (idOf := idsOf idA idB)
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
          wf w (pos_of_ramWordWindow hWin) (fsQ q)
          (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q)
          (sessionClassesAbs Pt ℓ w n q).fs
          (sessionClassesAbs Pt ℓ w n q).pub
          (sessionClassesAbs Pt ℓ w n q).slot

/-- Named residual congruence obligation (`FsCongrW` on compiled RAM maps and `dslMaps`) at
`fsWF_pub` / `fsWF_slot`. -/
@[expose] def FsCongrResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := fsWF_pub Pt ℓ w q
            slot := fsWF_slot Pt ℓ w
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
          ((compileFsRAMRedsR ℓ Pt C encT w (pos_of_ramWordWindow hWin)
            (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q) R.fs).toMaps
            (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w (fsQ q) (qep + 1)) ∧
        FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
          (dslMaps q R).fs

/-- Assemble `LinkSlices.FsSlice` at concrete `fsCompileCodeInst`, `fsWF_pub`, and `fsWF_slot`. -/
@[expose] def fsSliceOfResidual {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (hSim : FsSimResidual Pt ℓ w n hWin)
    (hCongr : FsCongrResidual Pt ℓ w n hWin) :
    FsSlice (Pt := Pt) ℓ w n hWin where
  fs C _ idA idB _ _ encT _ _ _ q :=
    fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q
  WF_pub _ _ q := fsWF_pub Pt ℓ w q
  WF_slot _ _ _ := fsWF_slot Pt ℓ w
  sim_fs := hSim
  congr_fs := hCongr

end Computational.Proofs.WordRAM.Session.FsSliceInst
