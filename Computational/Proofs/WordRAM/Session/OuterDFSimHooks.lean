/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import SnapWFProd appears in GhostSnapWF and SnapsWF
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import fig8ChalAnsA_at, dfChalAnsA_at, f8SessQueryCodeAll_at, and dfSessQueryCodeAll_at appear in RedGenOK1 signatures
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin

/-!
# Quadratic Headroom, `outerOpHooks`, and `GhostSnapWF` Bounds for `simFig8` & `simDeliverForge` (`OuterDFSimHooks`)

**Not trusted.** Provides three shared building blocks for `OuterDFSimSOK`:

1. **Quadratic `w ≥ 64` word-width headroom (`sessionRAMTimeMax_fits_headroom64`) (§1)**:
   extracts `2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w`
   from `64 ≤ w` and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`.
2. **Wire & SPQR-state `OpHooks` (`outerPureHooks`, `outerOpHooks`) and soundness (§2)**:
   extends `SessLiftSOK.sessPureHooks` with exact output shapes for `.parsePreKeyWire`,
   `.partneredInnerBytes`, `.wireInnerBytes`, `.spqrParsePreamble`, `.spqrStateJoin`, and
   `.spqrStateSplit` (`links.length ≤ 4`, `prevEntries.length ≤ 2201`, `v1.length ≤ 64000`).
3. **Snapshot invariant `GhostSnapWF` / `SnapsWF` and direct `.ghostStateSplit` / `.ghostStateJoin`
   bounds (§3)**:
   proves `Sat`, `Caps w` (`64 ≤ w`), `ValFitsW w`, and `Fits w (opFitsK * w * (ioW + 1))` directly on
   `ghostSplitEval` (under `GhostSnapWF`) and `ghostJoinEval` (under `ghostCorrPartsShp`), bypassing
   `NatRange.aExpr`'s conservative `Caps w ghostPartsT` check on `.ghostStateSplit` at `w = 64`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicPureOp B BV256 GhostStT IdKey PK PU32 SMTag SMTagDF Ty U32 U64 U8
  atomicPureOps atomicSessionOps atomicSig bits drRecvChainT drSenderChainT e2eDecodePreKeyMsg
  e2eExpectedPreKeyMsg e2eHdrOfPreKeyMsg e2ePartneredInnerBytes e2eWireInnerBytes fig8SmIface
  fig8SmIfaceDF ghostJoinEval ghostPartsT ghostSplitEval ghostStIo hdrOfV hdrT hdrV partyToBool
  splitSpqrPrev spqrChainT spqrChainToV spqrDirT spqrDirToV spqrEpochLinkT spqrJoinEval
  spqrParamsT spqrParamsToV spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT spqrVnToV)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps OpHooks Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genOpHooks overrideHooks override_sound)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8Compile (liftSessBaseRed reSampEC sessBaseIface
  sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at dfSessQueryCodeAll_at f8SessQueryCodeAll_at fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessRedGenOK1_spqrExtCode
  sessSpqrExtCode v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessCap sessCap_sound sessPureHooks sessPureHooks_sound sumOpHooks sumOpHooks_sound)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-! ## §1. Quadratic `w ≥ 64` Word-Width Headroom -/

/-- Strengthened `w ≥ 64` word-width headroom from `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`,
retaining the `(w + 1) ≥ 65` multiplier on the quadratic ratchet term so `2 ^ 50 * (q + 2)` and
`2 ^ 48 * (q + 2) ^ 2` fit simultaneously for every `q ≥ 0`. -/
theorem sessionRAMTimeMax_fits_headroom64 {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [hJumps]
    have h1 : 2 ^ 26 ≤ 2 ^ 12 * (25000 + (Nat.log 2 (qep + 1) + 1)) := by omega
    have h2 := Nat.mul_le_mul_left ((q + 3) ^ 2) h1
    nlinarith
  have hTimeGe : 2 ^ 42 * (q + 3) ^ 2 + 1024 * (q + 3) * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    nlinarith
  have hw65 : 65 ≤ w + 1 := by omega
  have h65 : 2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 ≤ 65 * (2 ^ 43 * (q + 3) ^ 2) := by nlinarith
  have hmul : 65 * (2 ^ 43 * (q + 3) ^ 2) ≤ (w + 1) * (2 ^ 43 * (q + 3) ^ 2) := Nat.mul_le_mul_right _ hw65
  have h1 : 2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    nlinarith
  exact lt_of_le_of_lt h1 hp

/-! ## §2. Wire & SPQR-State `OpHooks` (`outerPureHooks`, `outerOpHooks`) and Soundness -/

section OuterHooks

theorem splitSpqrPrev_len_le : ∀ (fuel : ℕ) (bs : Bytes),
    (splitSpqrPrev fuel bs).1.length ≤ fuel ∧ (splitSpqrPrev fuel bs).2.length ≤ 35
  | 0, bs => ⟨by simp [splitSpqrPrev], List.length_take_le 35 bs⟩
  | fuel + 1, bs => by
      simp only [splitSpqrPrev]
      split_ifs with hlt
      · dsimp only; exact ⟨Nat.zero_le _, by omega⟩
      · obtain ⟨h1, h2⟩ := splitSpqrPrev_len_le fuel (bs.drop 36)
        exact ⟨Nat.succ_le_succ h1, h2⟩

/-- Exact constant shape of `hdrT` (`HandshakeHdr`: two 32-byte keys, three `PU32` IDs, and one
1568-byte ML-KEM ciphertext). -/
@[expose] def hdrConstShp {ℓ : ℕ} {Pt : Type} : Shp (hdrT (ℓ := ℓ) (Pt := Pt)) :=
  ((1, 289), ((1, 289), ((1, 32), ((1, 32), ((1, 32), (1, 14113))))))

/-- Exact constant shape of `spqrStatePartsT` produced by `spqrSplitEval`:
`v1?` is `.take 64000`, `authKey`/`next`/`nextRoot` are `.take 64`, `links` is `.take 4`,
`prevEntries` has length `≤ 2201`, and `prevTail` has length `≤ 35`. -/
@[expose] def spqrStatePartsConstShp {ℓ : ℕ} {Pt : Type} :
    Shp (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)) :=
  let paramsShp : Shp (spqrParamsT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (1, 32))
  let vnShp : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) := ((2, 577), ((1, 32), ((1, 32), paramsShp)))
  let prevEntryShp : Shp (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (1, 256))
  let dirShp : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((2, 577), ((2201, prevEntryShp), (1, 316))))
  let linkShp : Shp (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) := (dirShp, dirShp)
  let chainShp : Shp (spqrChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((1, 32), ((1, 64), ((4, linkShp), ((2, 577), ((1, 64), paramsShp)))))
  ((2000, 576001), (vnShp, chainShp))

/-- Additional pure operators refined beyond `SessLiftSOK.sessPureHooks`. -/
@[expose] def isOuterPureExtra : AtomicPureOp → Bool
  | .parsePreKeyWire | .partneredInnerBytes | .wireInnerBytes
  | .spqrParsePreamble | .spqrStateJoin | .spqrStateSplit => true
  | _ => false

/-- Tighter output shapes for the 6 outer wire / SPQR-state pure operators. -/
@[expose] def outerPureExtraShp (ℓ : ℕ) (Pt : Type) :
    (o : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom o) → Shp ((atomicPureOps ℓ Pt).cod o)
  | .parsePreKeyWire, s => ((1, 32), (hdrConstShp, (show ℕ × ℕ from s)))
  | .partneredInnerBytes, s =>
      (show Unit × (ℕ × ℕ) × Shp (hdrT (ℓ := ℓ) (Pt := Pt)) × (ℕ × ℕ) from s).2.2.2
  | .wireInnerBytes, s => (show ℕ × ℕ from s)
  | .spqrParsePreamble, s => ((1, 8), ((1, 64), ((1, 32), (show ℕ × ℕ from s))))
  | .spqrStateJoin, _ => ((11000 : ℕ), 9 * 352000 + 1)
  | .spqrStateSplit, _ => spqrStatePartsConstShp (ℓ := ℓ) (Pt := Pt)
  | o, s => (sessPureHooks ℓ Pt).opShp o s

/-- Outer wire + SPQR-state `OpHooks` on `atomicPureOps ℓ Pt`. -/
@[expose] def outerPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) :=
  let H1 := sessPureHooks ℓ Pt
  overrideHooks H1 { opShp := outerPureExtraShp ℓ Pt, opIo := H1.opIo } isOuterPureExtra


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

private theorem sat_bytes_le (w : ℕ+) {sb se : ℕ}
 {c ys : Bytes} (hc : SatE (.base (.bytes w)) (sb, se) c)
 (hlen : ys.length ≤ c.length) :
    SatE (.base (.bytes w)) (sb, se) ys := by
  dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks] at hc ⊢
  obtain ⟨hb, he⟩ := hc
  rw [aEnc_bytes_length] at he ⊢
  exact ⟨(Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlen w.val) 1)).trans hb, by omega⟩

private theorem sat_hdrConstShp
 (m : CryptoVerification.E2E.PreKeyMessageFields) :
    SatE (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp (hdrV (e2eHdrOfPreKeyMsg m)) := by
  have hik : (e2eHdrOfPreKeyMsg m).ikAPk.length = 32 := by
    change (List.map _ m.idPub.val).length = 32; rw [List.length_map]; exact m.idPub.2
  have hek : (e2eHdrOfPreKeyMsg m).ekAPk.length = 32 := by
    change (List.map _ m.baseKey.val).length = 32; rw [List.length_map]; exact m.baseKey.2
  have hct : (e2eHdrOfPreKeyMsg m).kemCt.length = 1568 := by
    change (List.map _ m.kyberCt.val).length = 1568; rw [List.length_map]; exact m.kyberCt.2
  have hpu32 : ∀ u : UInt32, SatE PU32 (1, 32) u := fun u =>
    ⟨le_rfl, by change (BitCodec.encode u.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
  dsimp only [hdrT, hdrConstShp, hdrV, Sat]
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨hpu32 _, ⟨?_, ⟨hpu32 _, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · show ((e2eHdrOfPreKeyMsg m).ikAPk.length + 32 - 1) / 32 ≤ 1
    rw [hik]
  · show (sEnc (.pbytes 32) (e2eHdrOfPreKeyMsg m).ikAPk).length ≤ 289
    rw [aEnc_pbytes_length, hik]
  · show ((e2eHdrOfPreKeyMsg m).ekAPk.length + 32 - 1) / 32 ≤ 1
    rw [hek]
  · show (sEnc (.pbytes 32) (e2eHdrOfPreKeyMsg m).ekAPk).length ≤ 289
    rw [aEnc_pbytes_length, hek]
  · cases (e2eHdrOfPreKeyMsg m).opkId? with
    | none => exact trivial
    | some u => exact hpu32 u
  · show ((e2eHdrOfPreKeyMsg m).kemCt.length + 1568 - 1) / 1568 ≤ 1
    rw [hct]
  · show (sEnc (.pbytes 1568) (e2eHdrOfPreKeyMsg m).kemCt).length ≤ 14113
    rw [aEnc_pbytes_length, hct]

private theorem sat_spqrParams
 (p : CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    SatE (spqrParamsT (ℓ := ℓ) (Pt := Pt)) ((1, 32), (1, 32)) (spqrParamsToV p) :=
  ⟨⟨le_rfl, by change (BitCodec.encode p.maxJump).length ≤ 32; rw [encode_bv_length]⟩,
   ⟨le_rfl, by change (BitCodec.encode p.maxOooKeys).length ≤ 32; rw [encode_bv_length]⟩⟩

private theorem sat_spqrDir
 (d : CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) :
    SatE (spqrDirT (ℓ := ℓ) (Pt := Pt))
      ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) (spqrDirToV d) := by
  obtain ⟨h1, h2⟩ := splitSpqrPrev_len_le 2201 d.prev
  have hn := List.length_take_le 64 d.next
  dsimp only [spqrDirT, spqrPrevEntryT, spqrDirToV, U32, BV256, B, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
  refine ⟨⟨le_rfl, by change (BitCodec.encode d.ctr).length ≤ 32; rw [encode_bv_length]⟩,
    ⟨⟨by show ((d.next.take 64).length + 32 - 1) / 32 ≤ 2; omega, ?_⟩,
     ⟨⟨h1, fun e _ =>
        ⟨⟨le_rfl, by change (BitCodec.encode e.1).length ≤ 32; rw [encode_bv_length]⟩,
         ⟨le_rfl, by change (BitCodec.encode e.2).length ≤ 256; rw [encode_bv_length]⟩⟩⟩,
      ⟨by show ((splitSpqrPrev 2201 d.prev).2.length + 35 - 1) / 35 ≤ 1; omega, ?_⟩⟩⟩⟩
  · show (sEnc (.bytes 32) (d.next.take 64)).length ≤ 577
    rw [aEnc_bytes_length]; omega
  · show (sEnc (.bytes 35) (splitSpqrPrev 2201 d.prev).2).length ≤ 316
    rw [aEnc_bytes_length]; omega

end AutoVars

set_option linter.unusedSimpArgs false in
/-- Soundness of `outerPureHooks` with respect to `aEnc ℓ Pt`. -/
theorem outerPureHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (outerPureHooks ℓ Pt).Sound (aEnc ℓ Pt) := by
  have hBase := sessPureHooks_sound ℓ Pt hPt
  refine override_sound (aEnc ℓ Pt) _ _ isOuterPureExtra hBase ?_
  intro p ho s x hx
  refine ⟨?_, (hBase p s x hx).2⟩
  cases p <;> simp only [isOuterPureExtra, Bool.false_eq_true] at ho <;>
    dsimp only [atomicPureOps, AtomicPureOp.eval, outerPureExtraShp] at hx ⊢
  case parsePreKeyWire =>
    rcases s with ⟨sb, se⟩
    cases hdec : e2eDecodePreKeyMsg x with
    | none => exact trivial
    | some m =>
        dsimp only [Option.map, Sat]
        exact ⟨⟨le_rfl, by change (BitCodec.encode m.regId).length ≤ 32; rw [encode_bv_length]⟩,
          ⟨sat_hdrConstShp m, sat_bytes_le 32 hx (List.length_take_le x.length m.inner)⟩⟩
  case partneredInnerBytes =>
    rcases x with ⟨bobAcc, regIdA, hdr, c⟩
    rcases s with ⟨_, _, _, sb, se⟩
    have hc : Sat (aEnc ℓ Pt) (.base (.bytes 32)) (sb, se) c := hx.2.2.2
    dsimp only [e2ePartneredInnerBytes]
    split_ifs
    · cases e2eDecodePreKeyMsg c with
      | none => exact trivial
      | some m =>
          dsimp only
          split_ifs
          · exact sat_bytes_le 32 hc (List.length_take_le c.length m.inner)
          · exact trivial
    · cases e2eDecodePreKeyMsg c with
      | some m =>
          dsimp only
          split_ifs
          · exact sat_bytes_le 32 hc (List.length_take_le c.length m.inner)
          · exact trivial
      | none =>
          dsimp only
          cases c with
          | nil => exact trivial
          | cons t body =>
              dsimp only
              split_ifs
              · exact sat_bytes_le 32 hc (Nat.le_succ body.length)
              · exact trivial
  case wireInnerBytes =>
    rcases s with ⟨sb, se⟩
    dsimp only [e2eWireInnerBytes]
    cases e2eDecodePreKeyMsg x with
    | some m => exact sat_bytes_le 32 hx (List.length_take_le x.length m.inner)
    | none =>
        dsimp only
        cases x with
        | nil => exact trivial
        | cons t body =>
            dsimp only
            split_ifs
            · exact sat_bytes_le 32 hx (Nat.le_succ body.length)
            · exact trivial
  case spqrParsePreamble =>
    rcases s with ⟨sb, se⟩
    split
    · rename_i pr _
      exact ⟨⟨le_rfl, by change (BitCodec.encode pr.version).length ≤ 8; rw [encode_bv_length]⟩,
        ⟨⟨le_rfl, by change (BitCodec.encode pr.epoch).length ≤ 64; rw [encode_bv_length]⟩,
         ⟨⟨le_rfl, by change (BitCodec.encode pr.index).length ≤ 32; rw [encode_bv_length]⟩,
          sat_bytes_le 32 hx (List.length_take_le x.length pr.remaining)⟩⟩⟩
    · exact trivial
  case spqrStateJoin =>
    have hlen : (spqrJoinEval x).length ≤ 352000 := by
      dsimp only [spqrJoinEval]
      exact List.length_take_le (32 * 11000) _
    dsimp only [AtomicPureOp.cod, B, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
    refine ⟨by show ((spqrJoinEval x).length + 32 - 1) / 32 ≤ 11000; omega, ?_⟩
    show (aEnc ℓ Pt (.bytes 32) (spqrJoinEval x)).length ≤ 9 * 352000 + 1
    rw [aEnc_bytes_length]; omega
  case spqrStateSplit =>
    dsimp only [spqrSplitEval]
    split
    · exact trivial
    · rename_i st _
      dsimp only [AtomicPureOp.cod, spqrStatePartsT, spqrVnT, spqrChainT, spqrEpochLinkT,
        spqrParamsT, Ty.opt, U32, U64, B, spqrStatePartsConstShp, Sat, atomicSig,
        ReductionDsl.AtomicSort.blocks]
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · cases st.inner with
        | none => exact trivial
        | some iv =>
            rcases iv with ⟨v⟩
            dsimp only [Option.map, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
            have hv := List.length_take_le 64000 (CryptoVerification.LibsignalSpqrV1.V1State.encodeRaw v)
            refine ⟨by show ((v.encodeRaw.take 64000).length + 32 - 1) / 32 ≤ 2000; omega, ?_⟩
            show (aEnc ℓ Pt (.bytes 32) (_)).length ≤ 576001
            rw [aEnc_bytes_length]; omega
      · cases st.versionNegotiation with
        | none => exact trivial
        | some vn =>
            dsimp only [Option.map, spqrVnToV, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
            have ha := List.length_take_le 64 vn.authKey
            refine ⟨⟨by show ((vn.authKey.take 64).length + 32 - 1) / 32 ≤ 2; omega, ?_⟩,
              ⟨⟨le_rfl, by change (BitCodec.encode vn.direction).length ≤ 32; rw [encode_bv_length]⟩,
               ⟨⟨le_rfl, by change (BitCodec.encode vn.minVersion).length ≤ 32; rw [encode_bv_length]⟩, ?_⟩⟩⟩
            · show (aEnc ℓ Pt (.bytes 32) (vn.authKey.take 64)).length ≤ 577
              rw [aEnc_bytes_length]; omega
            · cases vn.chainParams with
              | none => exact trivial
              | some cp => exact sat_spqrParams cp
      · cases st.chain with
        | none => exact trivial
        | some ch =>
            dsimp only [Option.map, spqrChainToV, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
            have hnr := List.length_take_le 64 ch.nextRoot
            refine ⟨⟨le_rfl, by change (BitCodec.encode ch.direction).length ≤ 32; rw [encode_bv_length]⟩,
              ⟨⟨le_rfl, by change (BitCodec.encode ch.currentEpoch).length ≤ 64; rw [encode_bv_length]⟩,
               ⟨⟨by rw [List.length_map]; exact List.length_take_le 4 ch.links, ?_⟩,
                ⟨⟨by show ((ch.nextRoot.take 64).length + 32 - 1) / 32 ≤ 2; omega, ?_⟩, ⟨⟨le_rfl,
                    by change (BitCodec.encode ch.sendEpoch).length ≤ 64; rw [encode_bv_length]⟩,
                  ?_⟩⟩⟩⟩⟩
            · intro lk hmem
              rw [List.mem_map] at hmem
              obtain ⟨lk0, _, rfl⟩ := hmem
              refine ⟨?_, ?_⟩
              · cases lk0.send with
                | none => exact trivial
                | some d => exact sat_spqrDir d
              · cases lk0.recv with
                | none => exact trivial
                | some d => exact sat_spqrDir d
            · show (aEnc ℓ Pt (.bytes 32) (ch.nextRoot.take 64)).length ≤ 577
              rw [aEnc_bytes_length]; omega
            · cases ch.params with
              | none => exact trivial
              | some cp => exact sat_spqrParams cp

/-- Full `OpHooks` on `atomicSessionOps` lifting `outerPureHooks` across the 4 `Ops.sum` layers. -/
@[expose] def outerOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpHooks (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sumOpHooks
    (sumOpHooks (sumOpHooks (sumOpHooks (outerPureHooks ℓ Pt) (genOpHooks _ (sessCap ℓ Pt)))
        (genOpHooks _ (sessCap ℓ Pt)))
      (genOpHooks _ (sessCap ℓ Pt)))
    (genOpHooks _ (sessCap ℓ Pt))

/-- Soundness of `outerOpHooks` with respect to `aEnc ℓ Pt`. -/
theorem outerOpHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (outerOpHooks ℓ Pt C K Dh encPt encT decT lam).Sound (aEnc ℓ Pt) := by
  have hcap := sessCap_sound ℓ Pt hPt
  have hSig := ReductionDsl.atomicSig_ioCapSound ℓ Pt
  have hAll := Computational.Proofs.WordRAM.Session.Fig8AstOps.sessOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam
  exact sumOpHooks_sound
    (sumOpHooks_sound (sumOpHooks_sound (sumOpHooks_sound (outerPureHooks_sound ℓ Pt hPt)
          (Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks_sound _ _ _ hcap
            (fun o x W h => hAll (.inl (.inl (.inl (.inr o)))) x W h) hSig))
        (Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks_sound _ _ _ hcap
          (fun o x W h => hAll (.inl (.inl (.inr o))) x W h) hSig))
      (Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks_sound _ _ _ hcap
        (fun o x W h => hAll (.inl (.inr o)) x W h) hSig))
    (Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks_sound _ _ _ hcap
      (fun o x W h => hAll (.inr o) x W h) hSig)

end OuterHooks

/-! ## §3. Snapshot Invariant `GhostSnapWF` & Direct `.ghostStateSplit` / `.ghostStateJoin` Bounds -/

section GhostSnapBounds

/-- Well-formedness of a stored corruption snapshot `g : GhostState Bytes` in `scSnaps`:
`SnapWFProd g` (`≤ 5` receiver chains, `≤ 2000` skipped 32-byte seeds per chain),
`epoch` and `chainEpochs` `≤ 2 ^ 61`, `chainEpochs.length ≤ 5`, and `|encode g| ≤ 2 ^ 25`. -/
@[expose] def GhostSnapWF (g : GhostState Bytes) : Prop :=
  SnapWFProd g ∧
    g.epoch ≤ 2 ^ 61 ∧
    (∀ ep ∈ g.chainEpochs, ep ≤ 2 ^ 61) ∧ g.chainEpochs.length ≤ 5 ∧ (BitCodec.encode g).length ≤ 2 ^ 25

/-- Snapshot-list invariant on `scSnaps`. -/
@[expose] def SnapsWF (snaps : List (Party × ℕ × GhostState Bytes)) : Prop := ∀ e ∈ snaps, GhostSnapWF e.2.2

/-- Tight concrete shape for `ghostPartsT` produced by `ghostSplitEval` on any `GhostSnapWF`
snapshot (`pqRatchetState` up to `2 ^ 25` encoded bits, `.nat` leaves `≤ 2 ^ 61`). -/
@[expose] def ghostSnapPartsShp {ℓ : ℕ} {Pt : Type} : Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) := (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (2 ^ 61, ((5, 2 ^ 61), (scShp, ((5, rcShp), (2 ^ 21, 2 ^ 25))))))))))))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem caps_ghostSnapPartsShp (hw64 : 64 ≤ w) : Caps w (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostSnapPartsShp := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B, ghostSnapPartsShp, Caps]
  refine ⟨trivial, ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨hf _ (by omega),
    ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨trivial, ⟨hf _ (by omega), ⟨⟨hf _ (by omega), hf _ (by omega)⟩,
       ⟨⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩,
        ⟨⟨hf _ (by omega), ⟨hf _ (by omega), ⟨⟨hf _ (by omega), hf _ (by omega)⟩,
          ⟨hf _ (by omega), ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩⟩⟩,
         hf _ (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem ghostSnapWF_pq_enc_len_le
 {g : GhostState Bytes} (hg : GhostSnapWF g) :
    (sEnc (.bytes 32) g.session.pqRatchetState).length ≤ 2 ^ 25 ∧ g.session.pqRatchetState.length ≤ 2 ^ 22 := by
  have heq := congrArg List.length (encode_ghostState_eq g)
  have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have hpq : (BitCodec.encode g.session.pqRatchetState).length ≤ 2 ^ 25 := by omega
  have ha : sEnc (.bytes 32) g.session.pqRatchetState = BitCodec.encode g.session.pqRatchetState := rfl
  have h9 := aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  rw [ha] at h9
  exact ⟨by rw [ha]; exact hpq, by omega⟩

/-- Every `GhostSnapWF` snapshot satisfies `Sat (aEnc ℓ Pt) ghostPartsT ghostSnapPartsShp
(ghostSplitEval g)`. -/
theorem ghostSnapWF_sat_parts
 {g : GhostState Bytes} (hg : GhostSnapWF g) :
    SatE (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostSnapPartsShp (ghostSplitEval g) := by
  obtain ⟨hpqEnc, hpqBytes⟩ := ghostSnapWF_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, Ty.opt, Ty.prod, Ty.list,
    PK, IdKey, BV256, U32, B, ghostSnapPartsShp, ghostSplitEval, Sat, atomicSig,
    ReductionDsl.AtomicSort.blocks]
  refine ⟨trivial, ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩,
    ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_identityKey_len]⟩,
     ⟨?_, ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
      ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩,
       ⟨trivial, ⟨hep, ⟨⟨hcEpsLen, hcEps⟩, ⟨?_, ⟨⟨?_, ?_⟩,
         ⟨by show (g.session.pqRatchetState.length + 32 - 1) / 32 ≤ 2 ^ 21; omega, hpqEnc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases g.session.remoteIdentity with
    | none => exact trivial
    | some ik =>
        exact ⟨le_rfl, by change (BitCodec.encode ik).length ≤ 256; rw [encode_identityKey_len]⟩
  · cases g.session.senderChain with
    | none => exact trivial
    | some sc =>
        dsimp only [Option.map, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
        exact ⟨⟨⟨le_rfl, by change (BitCodec.encode sc.ratchetKey.publicKey).length ≤ 256; rw [pk_len]⟩,
          ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩,
          ⟨⟨le_rfl, by change (BitCodec.encode sc.chainKey.key).length ≤ 256; rw [encode_bv_length]⟩,
           ⟨le_rfl, by change (BitCodec.encode sc.chainKey.index).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · rw [List.length_map]; exact List.length_take_le 5 _
  · intro rc' hmem
    rw [List.mem_map] at hmem
    obtain ⟨rc, hrcTake, rfl⟩ := hmem
    have hrcMem : rc ∈ g.session.receiverChains := List.mem_of_mem_take hrcTake
    obtain ⟨hmkLen, _⟩ := hrcEl rc hrcMem
    dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
    refine ⟨⟨le_rfl, by change (BitCodec.encode rc.senderRatchetKey).length ≤ 256; rw [pk_len]⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · cases rc.chainKey with
      | none => exact trivial
      | some ck =>
          dsimp only [Option.map, Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
          exact ⟨⟨le_rfl, by change (BitCodec.encode ck.key).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode ck.index).length ≤ 32; rw [encode_bv_length]⟩⟩
    · rw [List.length_map]; exact hmkLen
    · intro mk' hmk
      rw [List.mem_map] at hmk
      obtain ⟨mk, _, rfl⟩ := hmk
      dsimp only [Sat, atomicSig, ReductionDsl.AtomicSort.blocks]
      exact ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
        ⟨le_rfl, by change (BitCodec.encode mk.counter).length ≤ 32; rw [encode_bv_length]⟩⟩

/-- `ValFitsW w (aEnc ℓ Pt) ghostPartsT (ghostSplitEval g)` holds for all `64 ≤ w` whenever
`GhostSnapWF g`. -/
theorem ghostSnapWF_valFitsW_parts
 (hw64 : 64 ≤ w) {g : GhostState Bytes} (hg : GhostSnapWF g) :
    ValFitsW w (sEnc) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval g) :=
  valFitsW_of_sat (enc := sEnc) w _ ghostSnapPartsShp _
    (caps_ghostSnapPartsShp hw64) (ghostSnapWF_sat_parts hg)

private theorem sum_map_le_mul {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem opt_io_le {S : ReductionDsl.Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with
  | none => exact Nat.le_add_right 1 c
  | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le {S : ReductionDsl.Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le {S : ReductionDsl.Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

/-- Direct `ioW` and `Fits w (opFitsK * w * (ioW + 1))` bound for `.ghostStateSplit` under
`GhostSnapWF g` (`64 ≤ w ≤ 192`). -/
theorem ghostSnapWF_ioW_split
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {g : GhostState Bytes} (hg : GhostSnapWF g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1)) := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWF_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbits61 : bits (2 ^ 61) ≤ 64 := by decide
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by
    have := bits_mono hep; omega
  have hcEpsSum : ((g.chainEpochs : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 2 * g.chainEpochs.length :=
    sum_map_le_mul 2 (fun e => bits e / 256 + 1) g.chainEpochs
      (fun e he => by have := bits_mono (hcEps e he); omega)
  have hrcSum : (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
      5 * (8 + 2000 * 3) := by
    have hm := sum_map_le_mul 6008
      (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
      g.session.receiverChains (fun rc hrc => by
        obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
        have hmkSum := sum_map_le_mul 3
          (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
            (mk.seed.length + 31) / 32 + 2)
          rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
        omega)
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by
    unfold ghostStIo
    omega
  -- Also bound `Ty.io ghostPartsT (ghostSplitEval g)`
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 18 := by
    have hrem := opt_io_le (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) g.session.remoteIdentity fun _ _ => le_rfl
    have hsc := opt_io_le (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8)
      (Option.map
        (fun sc : CryptoGames.LibsignalSession.SenderChain =>
          ((sc.ratchetKey.publicKey, CryptoGames.HKDF.bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
           (sc.chainKey.key, sc.chainKey.index)))
        g.session.senderChain) fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := sSig)).list).io g.chainEpochs ≤ 1 + 2 * 5 :=
      list_io_le (a := Ty.nat (S := sSig)) 2 5 g.chainEpochs hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono (hcEps e he); omega
    have hrcs : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io
        ((g.session.receiverChains.take 5).map fun rc =>
          (rc.senderRatchetKey, (rc.chainKey.map (fun ck => (ck.key, ck.index)),
            rc.messageKeys.map (fun mk => (CryptoGames.HKDF.bytesToKey32 mk.seed, mk.counter))))) ≤
        1 + 6010 * 5 :=
      list_io_le 6010 5 _ (by rw [List.length_map]; exact List.length_take_le 5 _) fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨rc, hrc, rfl⟩ := hx
        have hmkL := (hrcEl rc (List.mem_of_mem_take hrc)).1
        exact (prod_io_le (ca := 2) le_rfl (prod_io_le (opt_io_le (c := 3) _ fun _ _ => le_rfl)
            (list_io_le 3 2000 _ (by rw [List.length_map]; exact hmkL) fun _ _ => le_rfl))).trans
          (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io g.session.pqRatchetState ≤ 2 ^ 17 + 1 := by
      show (g.session.pqRatchetState.length + 31) / 32 + 1 ≤ 2 ^ 17 + 1; omega
    exact (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 2) le_rfl
      (prod_io_le hrem (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl
        (prod_io_le (ca := 1) le_rfl (prod_io_le hepIo (prod_io_le hcEpsIo
          (prod_io_le hsc (prod_io_le hrcs hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 := by
    change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 22
    omega
  refine ⟨hioW, ?_⟩
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have hm1 : w ≤ 192 := hw192
    have hm2 : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1 ≤ 2 ^ 22 + 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hm1) hm2
    omega
  exact lt_of_lt_of_le hlt64 h2pow

end AutoVars

end GhostSnapBounds

end Computational.Proofs.WordRAM.Session.OuterDFSimHooks
