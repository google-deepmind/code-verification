/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AdvTransfer  -- proof-setup: allow-public-import re-exports MapsCongr/DslMaps/v1SessionRedsHaltedClamped for SessionRAMLink
public import Computational.Proofs.WordRAM.Form1.SessionMapsCaps  -- proof-setup: allow-public-import SessionMapsCaps proof for sessionSecureRAM_of_link
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import SessionRAMFamily/SessionRAMRedsOK/SessionSecureRAM appear in public signatures
import Computational.Proofs.WordRAM.Session.ToMapsCongr

/-!
# Conditional assembly of the word-RAM Session headline

`SessionSecureRAM ℓ` (Lemma 2, form 1) from a **link** (`SessionRAMLink`) between a word-RAM
family `D` and the `ReductionDsl` clamped family `v1SessionRedsHaltedClamped`:

* `ok`: the resource conjunct `SessionRAMRedsOK` (to be discharged from SC2's
  `liftCompileB_bounded` / `liftCompile2B_bounded` and SC7′'s `liftRed(2)_totalCost_le_add`);
* `agree`: the RAM adversary maps agree with the DSL maps on an adversary class `Kc qep q`
  (`MapsCongr.SessAgree`; to be discharged from `liftCompileB_capQ_eq` /
  `liftCompile2B_capQ_game_eq`);
* `pres`: the DSL maps preserve that class (`MapsCongr.SessPres`);
* `refuse`, `adv`: the session class is closed under `refuseCorrB0` and contains every `q`-query
  session adversary whose game queries fit in `n` bits.

The caps conjunct `SessionMapsCaps` is unconditional (SC1, `sessionMapsCaps_of_toMaps`), and the
advantage conjunct is `AdvTransfer.session_bias_le_G_of_agree`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open scoped ENNReal
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoVerification.E2E (v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (SessionRAMFamily SessionRAMRedsOK SessionSecureRAM
  sessionMapsCaps_of_toMaps sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow ramWireMax)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.AdvTransfer (session_bias_le_G_of_agreeW)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (sessCongr_of_toMaps)

namespace Computational.Proofs.WordRAM.Session.Assembly

/-- **The named link obligations** between a word-RAM Session family `D` (at word size `w`, wire
bound `n`) and the clamped `ReductionDsl` family, relative to adversary classes `Kc qep q`.

### Satisfiability argument (for real `X25519Pt` and fixed-width point codecs)
Take `D` to be the op-as-query lift and word-RAM compilation (`compileRedB` / `compileRed2B` over
`liftRestRed` / `liftRestRed2`, at `RAMMacros.none`) of `v1SessionRedsHaltedClamped ℓ`: primitive
ops (`sym`, `grp`, `spqr`, `ptEnc`, `ptDec`, `curve`) and `samplePt` are routed to
`sessPrimSpec ℓ Pt` via `OpQuerySess` / `OpQueryPad`, and remaining pure ops are compiled inline
under `ExtOKOn` (`CompMFTable`). Take `Kc qep q` to be the class of adversaries bounded in
game-query count by the semantic fuel (`q` for `sess`/`f8`/`df`, `min (2 * q) (q + 2)` for
`fs`/`pub`/`slot`, `q + 1` per seed for `prfFam`) whose game queries satisfy the wire bit bound `n`
(and `natFieldsFit w` on encoded `.nat` leaves):
* `adv` holds immediately when `(Kc qep q).sess X` is `SM.MakesAtMostQueries X q ∧ AllGameQueriesFit n X`
  (`smQT` has no `.nat` leaves, so `natFieldsFit` on `SessG` is vacuously `True`);
* `refuse` holds because `RefuseB0.refuseCorrB0` only drops refused `corr-B` queries and forwards
  every other game query verbatim, preserving both `SM.MakesAtMostQueries X q` and
  `AllGameQueriesFit n X`;
* `pres` holds because `v1SessionRedsHaltedClamped` satisfies `SessionCostedReductionFamilyBounded`
  (`HeadlineSession.v1SessionRedsHaltedClamped_bounded`), so `GRedBounded` static query soundness
  bounds the output query counts at every hop and all emitted epoch/message counters fit in `< 2 ^ 32 ≤ 2 ^ w`
  under `RAMWordWindow w`;
* `ok` holds via `LiftCompileSess.advRedOK_sessCompileB` / `advRed2OK_sessCompile2B` (and
  `LiftCompilePad` for FS / coin targets; `WireSurj` on `wireOtccaTargetIface`), `OpQueryCost`
  additive cost bounds against `spkHopBudgetN` / `spkLeakRedUBudgetN` / `ratchetCostBudgetN` /
  `ratchetFsAdapterBudgetN` / `fsRatchetCostBudgetN`, `SessionCodecsLawful`, and `Native/SessLay`
  deserializer layouts (where on `X25519Pt`, `bitCodecPt` has fixed 256-bit point encodings);
* `agree` holds via `LiftCompileSess.runAdv_sessCompileB` / `LiftCompileSessPt` + `ReSampDist.eval_reSampR`:
  compiled `reSampR` transducers re-sample wide bit vectors word-by-word via `.rand`, `capQ` caps
  `[qOut, c]` sit above the lifted DSL query/primitive counts by `GRedBounded`, and `ReSampDist`
  gives `MapsCongr.AdvEq` (`DEqS`) / `MapsCongr.PrgEq` (`=ᵈ`) against `dslMaps` on `Kc qep q`. -/
structure SessionRAMLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (ℓ w n : ℕ) (D : SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → MapsCongr.Classes Pt ℓ) : Prop where
  /-- Resource bounds (`SessionRAMRedsOK`) of every member. -/
  ok : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  /-- RAM maps (at `lam = 0`) agree with the DSL maps of the clamped family on `Kc qep q`. -/
  agree : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      MapsCongr.SessAgree (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q))
  /-- The DSL maps preserve the classes. -/
  pres : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    MapsCongr.SessPres (Kc qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  /-- The session class is closed under `refuseCorrB0`. -/
  refuse : ∀ (qep q : ℕ) X, (Kc qep q).sess X →
    (Kc qep q).sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X)
  /-- The session class contains every `q`-query adversary whose game queries fit in `n` bits. -/
  adv : ∀ (qep q : ℕ) (X : CryptoVerification.E2E.SessAdv ℓ),
    CryptoGames.SM.MakesAtMostQueries X q → AllGameQueriesFit n X → (Kc qep q).sess X

/-- **`WF`-indexed named link obligations (`w = 64` compatible)** between a word-RAM Session family
`D` (at word size `w`, wire bound `n`) and the clamped `ReductionDsl` family, relative to answer-fit
invariants `WF C qep q : MapsCongr.WFits Pt ℓ` and adversary classes `Kc qep q`.

### Satisfiability at word size `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
At `w = 64`, `FsG`, `FsPubG`, `Fig8G`, and `Fig8DFG` carry `ℕ` epoch/message counter leaves and
skipped-key lists in their answers, and `WireG` carries variable-length byte ciphertexts, so
compiled transducers agree with `dslMaps` on stateful challengers satisfying `ImplWFit` (`AdvEqW` in
`MapsCongr.SessAgreeW`) rather than unrestricted `AdvEq`:
* Take `WF C qep q` to bound `.nat` leaves in intermediate game answers by `< 2 ^ w` and list
  lengths within `< 2 ^ w` (`SessLay` + `SessAnsBridge`), and set `(WF C qep q).wire :=
  MapsCongr.wireGameFit (lWire C protoSignalCodec ℓ)` (whose `lWire` ciphertexts have byte length
  `≤ 128 + ℓ < 2 ^ 64` when `ℓ < 10 ^ 6`), discharging `wire` by `id`.
* `agree` holds via `Fig8LiftCostsClamped.fig8CompileAgree_clamped` /
  `outerDFCompileAgree_clamped`, `SpkCompile.spkCompileAgree_of_holes` /
  `outerCoinCompileAgree_of_holes` (using `compileRedB_eval_eqR_stateful_q` on `Reach`), and
  re-sampled FS compilation (`FsReSamp` + `FsExtCode`).
* `congr` holds on compiled transducers because for any `X, X'` with `AdvEqW WF_G X X'` and
  `X' ∈ Kc`, `X'` makes `≤ qF` game queries all satisfying `Q_in`, so under any `ImplWFit WF_W`
  challenger `X` has zero probability of issuing a query outside `Q_in` or past `qF` before receiving
  a non-`WF_G` answer, while along `Reach` + `Q_in` + `ImplWFit WF_W` the compiled phase preserves
  `InvN`/`Reach` and emits answers in `WF_G`.
* `ok`, `pres`, `refuse`, and `adv` hold identically to `SessionRAMLink`. -/
structure SessionRAMLinkW {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (ℓ w n : ℕ)
    (WF : Crypto → ℕ → ℕ → MapsCongr.WFits Pt ℓ) (D : SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → MapsCongr.Classes Pt ℓ) : Prop where
  /-- Resource bounds (`SessionRAMRedsOK`) of every member. -/
  ok : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  /-- `WF.wire` contains the support of `lWire C protoSignalCodec ℓ`'s challenger answers. -/
  wire : ∀ (C : Crypto) (qep q : ℕ) t y,
    MapsCongr.wireGameFit (lWire C protoSignalCodec ℓ) t y → (WF C qep q).wire t y
  /-- Composed RAM maps (at `lam = 0`) respect `AdvEqW`/`AdvEq`/`PrgEq` on `Kc qep q`. -/
  congr : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      MapsCongr.SessCongrW (WF C qep q) (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
  /-- RAM maps (at `lam = 0`) agree in `SessAgreeW` with the DSL maps of the clamped family on
  `Kc qep q`. -/
  agree : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      MapsCongr.SessAgreeW (WF C qep q) (Kc qep q) qep q
        ((D C K idA idB Dh encPt encT decT 0 qep q).toMaps (Pt := Pt) (ℓ := ℓ)
          ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q))
  /-- The DSL maps preserve the classes. -/
  pres : ∀ (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ),
    MapsCongr.SessPres (Kc qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  /-- The session class is closed under `refuseCorrB0`. -/
  refuse : ∀ (qep q : ℕ) X, (Kc qep q).sess X →
    (Kc qep q).sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X)
  /-- The session class contains every `q`-query adversary whose game queries fit in `n` bits. -/
  adv : ∀ (qep q : ℕ) (X : CryptoVerification.E2E.SessAdv ℓ),
    CryptoGames.SM.MakesAtMostQueries X q → AllGameQueriesFit n X → (Kc qep q).sess X

end Computational.Proofs.WordRAM.Session.Assembly
