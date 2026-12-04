/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM

/-!
# Native layouts and exact-bit serializers for all PQXDH reduction boundary types

**Not trusted.**

Provides native input layouts (`Lay (S := pqAtomicSig) t`) and exact-bit output serializers
(`NSerI w sEnc regLen t π`) for all 3 `KeyInd` and 7 `Auth` PQXDH reductions:

1. **Native wire round-trip lemmas (§1)**:
   `nativeWire_decodeOut_encode`, `keyIndGame_decR_encode`, `authGame_decR_encode`.
2. **Input layouts, `LayOK`, `layEnc = BitCodec.encode`, `ValFitsW`, and slope/const/width bounds (§2–§4)**:
   * Simple boundary types: `unitLay`, `boolLay`, `pbPqLay k`, `pbPairLay a b`, `optPbLay k`,
     `fin2PairLay L`.
   * PQXDH records/ids: `bundleLay`, `hdrLay`, `preKeyMsgLay`, `sidLay S`.
   * Game queries: `keyIndQLay S` (`laySlope = 211 ≤ 275`, `layConst ≤ 25000`, `layWB = 14 ≤ 15`)
     and `authQLay` (`laySlope = 147`, `layConst ≤ 25000`, `layWB = 12 ≤ 13`), with `ValFitsW`
     under `SetupFits32 S`, `64 ≤ w`, and `Fits w |BitCodec.encode q|` (or `≤ cap < 2 ^ 60`).
3. **Exact-bit output serializers (`NSerI w sEnc regLen t π`) + `SmallP N` + linear bit-time (§5–§7)**:
   * Combinators `nserConst` (static bits, for unreachable arms) and `nserBranch` (sum branch
     dispatch without emitting a leading sum bit, for constructor-indexed sums).
   * Simple boundary serializers: `unitSer`, `boolSer`, `pbSer k`, `pbPairSer a b`,
     `pbTripleSer a b c` (`cpaWire` `ch`).
   * Game response serializers: `keyIndRSer` under `NoDhSecretsKeyInd` (`time ≤ 64 * |encode| + 4000`)
     and `authRSer` under `NoDhSecretsAuth` (`time ≤ 64 * |encode| + 5000`), plus 2-stage
     `handlePre` sum serializer `preSumSer` (`nserSum`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec WireCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits
  nativeWire)
open ReductionDsl (Sig Ty SigCodec AtomicSort pqAtomicSig PB PU32 FinT bundleT bundleV bundleOfV
  hdrT hdrV hdrOfV drKeyT drKeyOfV sidT sidV keyIndQT keyIndRT keyIndQenc keyIndRdec keyIndCodec
  pqKeyIndCodec dhSecretsT)
open SignalPqxdh (Setup SetupFits32 Bytes DRKey PreKeyBundleInput HandshakeHdr PreKeyMsg SessionId
  KeyIndQuery KeyIndResponse AuthQuery AuthResponse authMaxWireLen authMaxMsgLen)
open SignalPqxdh.NativeCodecs (instBitCodecUInt32 instBitCodecDRKey instBitCodecPreKeyBundleInput
  instBitCodecHandshakeHdr instBitCodecPreKeyMsg instBitCodecSessionId instBitCodecKeyIndQuery
  instBitCodecKeyIndResponse instBitCodecAuthQuery instBitCodecAuthResponse)
open SignalPqxdh.Costed (preKeyMsgT preKeyMsgV preKeyMsgOfV authQT authRT authQenc authRdec
  authCodec)
open SignalPqxdh.Security.RAM (keyIndGame authGame)

namespace Computational.Proofs.WordRAM.Native.PqPhaseLaySer

open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rT rZ fits_mono navFrom navFrom_append
  navIn_append navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_navCode qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc tagPay LayOK TagOK)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length qfree_wrConstSeq
  wrConstSeq_ok wrPre_mono wrPost_data det_after_navSer NSerPre NSerI nserPrefixed nserUnit
  nserBool nserNat nserBase nserProd nserOpt nserSum)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay pb_layOK layOK_opt_all)
open Computational.Proofs.WordRAM.Native.DesCost (layWB)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay NoListTag laySlope layConst layMaxK
  layPhaseDesLen finLay fin_layEnc fin_layOK pu32Lay pu32_layEnc pu32_layOK)
open Computational.Proofs.WordRAM.Native.PqQuerySer (noTbl_of_tyFlat tyNodes_pos flatSer
  flatSer_bits flatSer_len_le sp_flatSer sp_iteC sp_navCode sp_wrConstSeq)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes lawful_optBytes
  lawful_keyIndResponse lawful_authResponse)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets isDhSecretsTy)

/-! ## 1. Native wire round-trip lemmas -/

theorem lawful_unit : LawfulBitCodec Unit := by
  intro u rest
  cases u
  rfl

theorem nativeWire_decodeOut_encode {α : Type} [BitCodec α] (h : LawfulBitCodec α) (d x : α) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x := by
  unfold WireCodec.decodeOut nativeWire
  have hx := h x []
  rw [List.append_nil] at hx
  simp [hx]

@[simp] theorem nativeWire_unit_decodeOut (d x : Unit) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode lawful_unit d x

@[simp] theorem nativeWire_bool_decodeOut (d x : Bool) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode lawfulBitCodec_bool d x

@[simp] theorem nativeWire_bytes_decodeOut (d x : Bytes) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode lawful_bytes d x

@[simp] theorem nativeWire_bytesPair_decodeOut (d x : Bytes × Bytes) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode (lawfulBitCodec_prod lawful_bytes lawful_bytes) d x

@[simp] theorem nativeWire_bytesTriple_decodeOut (d x : Bytes × Bytes × Bytes) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode
    (lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)) d x

@[simp] theorem nativeWire_optBytes_decodeOut (d x : Option Bytes) :
    (nativeWire d).decodeOut (BitCodec.encode x) = x :=
  nativeWire_decodeOut_encode lawful_optBytes d x

@[simp] theorem keyIndGame_encQ (S : Setup) (q : KeyIndQuery S) :
    (keyIndGame S).encQ q = BitCodec.encode q := rfl

@[simp] theorem keyIndGame_decR_encode (S : Setup) (q : KeyIndQuery S) (r : KeyIndResponse) :
    (keyIndGame S).decR q (BitCodec.encode r) = r :=
  nativeWire_decodeOut_encode lawful_keyIndResponse _ r

@[simp] theorem authGame_encQ (S : Setup) (q : AuthQuery S) :
    (authGame S).encQ q = BitCodec.encode q := rfl

@[simp] theorem authGame_decR_encode (S : Setup) (q : AuthQuery S) (r : AuthResponse) :
    (authGame S).decR q (BitCodec.encode r) = r :=
  nativeWire_decodeOut_encode lawful_authResponse _ r

/-! ## 2. Generic `ValFitsW` from encoded bit-length on `.nat`-free layouts -/

section ValFitsFromLen

variable {S : Sig}

mutual

/-- Boolean check that a layout contains neither `.list` nor `.nat`/`.natFix`. -/
@[expose] def NoNatListLay : {t : Ty S} → Lay t → Bool
  | _, .unit => true
  | _, .bool => true
  | _, .nat => false
  | _, .natFix _ => false
  | _, .base _ _ => true
  | _, .opt L => NoNatListLay L
  | _, .sum L M => NoNatListLay L && NoNatListLay M
  | _, .prod L M => NoNatListLay L && NoNatListLay M
  | _, .list _ => false
  | _, .tag T => NoNatListTag T

/-- Boolean check that every branch of a tag chain contains neither `.list` nor `.nat`/`.natFix`. -/
@[expose] def NoNatListTag : {t : Ty S} → TagLay t → Bool
  | _, .one L => NoNatListLay L
  | _, .cons L T => NoNatListLay L && NoNatListTag T

end

mutual

/-- On any `.nat`-free, list-free layout `L`, every base payload is a substring of `layEnc enc L v`,
so `Fits w |layEnc enc L v|` immediately implies `ValFitsW w enc t v`! -/
theorem valFitsW_of_noNatList {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (L : Lay t), NoNatListLay L = true → ∀ (v : t.denote),
      Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .opt _, _, none, _ => trivial
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ => Bool.noConfusion h
  | _, .base _ _, _, _, hf => by simpa [layEnc, ValFitsW] using hf
  | _, .opt L, h, some a, hf => valFitsW_of_noNatList enc L h a (fits_mono hf (by simp [layEnc]))
  | _, .sum L _, h, .inl a, hf => valFitsW_of_noNatList enc L (Bool.and_eq_true_iff.1 h).1 a (fits_mono hf (by simp [layEnc]))
  | _, .sum _ M, h, .inr b, hf => valFitsW_of_noNatList enc M (Bool.and_eq_true_iff.1 h).2 b (fits_mono hf (by simp [layEnc]))
  | _, .prod L M, h, v, hf => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; simp only [layEnc, List.length_append] at hf
      exact ⟨valFitsW_of_noNatList enc L h1 v.1 (fits_mono hf (by omega)), valFitsW_of_noNatList enc M h2 v.2 (fits_mono hf (by omega))⟩
  | _, .tag T, h, v, hf => by simp only [layEnc, List.length_append] at hf; exact valFitsW_of_noNatListTag enc T h v (fits_mono hf (by omega))

theorem valFitsW_of_noNatListTag {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {t : Ty S} (T : TagLay t), NoNatListTag T = true → ∀ (v : t.denote),
      Fits w (tagPay enc T v).length → ValFitsW w enc t v
  | _, .one L, h, v, hf => valFitsW_of_noNatList enc L h v (by simpa [tagPay] using hf)
  | _, .cons L _, h, .inl a, hf => valFitsW_of_noNatList enc L (Bool.and_eq_true_iff.1 h).1 a (by simpa [tagPay] using hf)
  | _, .cons _ T, h, .inr b, hf => valFitsW_of_noNatListTag enc T (Bool.and_eq_true_iff.1 h).2 b (by simpa [tagPay] using hf)

end

end ValFitsFromLen

/-! ## 3. Simple boundary layouts (`Unit`, `Bool`, `PB k`, pairs, options) -/

@[expose] def unitLay : Lay (S := pqAtomicSig) .unit := .unit
@[expose] def boolLay : Lay (S := pqAtomicSig) .bool := .bool
@[expose] def pbPqLay (k : ℕ+) : Lay (S := pqAtomicSig) (PB k) := pbLay (ℓ := 0) (Pt := Empty) k
@[expose] def pbPairLay (a b : ℕ+) : Lay (S := pqAtomicSig) (.prod (PB a) (PB b)) :=
  .prod (pbPqLay a) (pbPqLay b)
@[expose] def optPbLay (k : ℕ+) : Lay (S := pqAtomicSig) (.opt (PB k)) := .opt (pbPqLay k)
@[expose] def fin2PairLay {t : Ty pqAtomicSig} (L : Lay t) : Lay (.prod .bool t) :=
  .prod boolLay L

@[simp] theorem unit_layEnc (u : Unit) :
    layEnc (sEnc (S := pqAtomicSig)) unitLay u = BitCodec.encode u := by
  simp [unitLay, layEnc]; rfl

theorem unit_layOK (u : Unit) : LayOK (sEnc (S := pqAtomicSig)) unitLay u := by
  simp [unitLay, LayOK]

@[simp] theorem bool_layEnc (b : Bool) :
    layEnc (sEnc (S := pqAtomicSig)) boolLay b = BitCodec.encode b := by
  simp [boolLay, layEnc]; rfl

theorem bool_layOK (b : Bool) : LayOK (sEnc (S := pqAtomicSig)) boolLay b := by
  simp [boolLay, LayOK]

@[simp] theorem pbPq_layEnc (k : ℕ+) (x : Bytes) :
    layEnc (sEnc (S := pqAtomicSig)) (pbPqLay k) x = BitCodec.encode x := by
  simp only [pbPqLay, pbLay, layEnc]; rfl

theorem pbPq_layOK (k : ℕ+) (x : Bytes) :
    LayOK (sEnc (S := pqAtomicSig)) (pbPqLay k) x := by
  simp only [pbPqLay, pbLay, LayOK]
  exact PqAnsBridge.sEnc_eq_aEnc ▸ (by simpa [pbLay, LayOK] using pb_layOK (ℓ := 0) (Pt := Empty) k x)

@[simp] theorem pbPair_layEnc (a b : ℕ+) (x : Bytes × Bytes) :
    layEnc (sEnc (S := pqAtomicSig)) (pbPairLay a b) x = BitCodec.encode x := by
  simp only [pbPairLay, layEnc, pbPq_layEnc]; rfl

theorem pbPair_layOK (a b : ℕ+) (x : Bytes × Bytes) :
    LayOK (sEnc (S := pqAtomicSig)) (pbPairLay a b) x := by
  simp only [pbPairLay, LayOK]
  exact ⟨pbPq_layOK a x.1, pbPq_layOK b x.2⟩

@[simp] theorem optPb_layEnc (k : ℕ+) (x : Option Bytes) :
    layEnc (sEnc (S := pqAtomicSig)) (optPbLay k) x = BitCodec.encode x := by
  unfold optPbLay
  exact PqLay.layEnc_opt_codec (sEnc (S := pqAtomicSig)) (pbPqLay k) inferInstance (pbPq_layEnc k) x

theorem optPb_layOK (k : ℕ+) (x : Option Bytes) :
    LayOK (sEnc (S := pqAtomicSig)) (optPbLay k) x := by
  unfold optPbLay
  exact layOK_opt_all (sEnc (S := pqAtomicSig)) (pbPqLay k) (pbPq_layOK k) x

@[simp] theorem fin2Pair_layEnc {t : Ty pqAtomicSig} (L : Lay t) (b : Bool) (y : t.denote) :
    layEnc (sEnc (S := pqAtomicSig)) (fin2PairLay L) (b, y) =
      BitCodec.encode b ++ layEnc (sEnc (S := pqAtomicSig)) L y := by
  simp only [fin2PairLay, layEnc, bool_layEnc]

theorem fin2Pair_layOK {t : Ty pqAtomicSig} (L : Lay t) {b : Bool} {y : t.denote}
    (hy : LayOK (sEnc (S := pqAtomicSig)) L y) :
    LayOK (sEnc (S := pqAtomicSig)) (fin2PairLay L) (b, y) := by
  simp only [fin2PairLay, LayOK]
  exact ⟨bool_layOK b, hy⟩

/-! ## 4. PQXDH composite & game query layouts (`keyIndQLay S`, `authQLay`) -/

/-- Native layout of `bundleT` (`PreKeyBundleInput`). -/
@[expose] def bundleLay : Lay (S := pqAtomicSig) (bundleT (ℓ := 0) (Pt := Empty)) :=
  .prod (pbPqLay 32) (.prod pu32Lay (.prod (pbPqLay 32) (.prod (pbPqLay 64)
    (.prod (.opt (.prod pu32Lay (pbPqLay 32)))
      (.prod pu32Lay (.prod (pbPqLay 1568) (pbPqLay 64)))))))

/-- Native layout of `hdrT` (`HandshakeHdr`). -/
@[expose] def hdrLay : Lay (S := pqAtomicSig) (hdrT (ℓ := 0) (Pt := Empty)) :=
  .prod (pbPqLay 32) (.prod (pbPqLay 32) (.prod pu32Lay
    (.prod (.opt pu32Lay) (.prod pu32Lay (pbPqLay 1568)))))

/-- Native layout of `preKeyMsgT` (`PreKeyMsg`). -/
@[expose] def preKeyMsgLay : Lay (S := pqAtomicSig) preKeyMsgT :=
  .prod hdrLay (.prod (pbPqLay 32) (.prod (pbPqLay authMaxWireLen) (pbPqLay authMaxWireLen)))

/-- Native layout of `sidT S` (`SessionId S`). -/
@[expose] def sidLay (S : Setup) : Lay (S := pqAtomicSig) (sidT (ℓ := 0) (Pt := Empty) S) :=
  .tag (.cons (.prod (finLay S.N_id) (finLay S.N_send_opk))
    (.cons (.prod (finLay S.N_id) (finLay S.N_send_no_opk))
      (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_recv) (finLay S.N_opk)))
        (.one (.prod (finLay S.N_id) (.prod (finLay S.N_recv) (finLay S.N_no_opk)))))))

/-- Native layout of `keyIndQT S = (pqKeyIndCodec S).Q` (`KeyIndQuery S`). -/
@[expose] def keyIndQLay (S : Setup) :
    Lay (S := pqAtomicSig) (keyIndQT (ℓ := 0) (Pt := Empty) S) :=
  .tag (.cons (finLay S.N_id)
    (.cons (finLay S.N_id)
    (.cons (.prod (finLay S.N_id) (finLay S.N_recv))
    (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_recv) (finLay S.N_opk)))
    (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_send_opk) bundleLay))
    (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_send_no_opk) bundleLay))
    (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_recv) (.prod (finLay S.N_opk) hdrLay)))
    (.cons (.prod (finLay S.N_id) (.prod (finLay S.N_recv) (.prod (finLay S.N_no_opk) hdrLay)))
    (.cons (sidLay S)
    (.cons (pbPqLay 192)
    (.cons unitLay
    (.cons (sidLay S)
    (.cons (pbPqLay 32)
      (.one (.prod (finLay S.N_id) (finLay S.N_recv))))))))))))))))

/-- Native layout of `authQT = (authCodec S).Q` (`AuthQuery S`). -/
@[expose] def authQLay : Lay (S := pqAtomicSig) authQT :=
  .tag (.cons .nat
    (.cons .nat
    (.cons (.prod .nat .nat)
    (.cons (.prod .nat (.prod .nat .nat))
    (.cons (.prod .nat (.prod .nat (.prod bundleLay
      (.prod (pbPqLay authMaxMsgLen) (pbPqLay authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod bundleLay
      (.prod (pbPqLay authMaxMsgLen) (pbPqLay authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgLay)))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgLay)))
    (.cons (pbPqLay 192)
    (.cons (.prod (pbPqLay 32) (pbPqLay 32))
    (.cons unitLay
      (.one (pbPqLay 32)))))))))))))

theorem bundle_layOK (v : (bundleT (ℓ := 0) (Pt := Empty)).denote) :
    LayOK (sEnc (S := pqAtomicSig)) bundleLay v := by
  simp only [bundleLay, LayOK]
  exact ⟨pbPq_layOK 32 _, pu32_layOK _, pbPq_layOK 32 _, pbPq_layOK 64 _,
    layOK_opt_all (sEnc (S := pqAtomicSig)) (.prod pu32Lay (pbPqLay 32))
      (fun p => by simp only [LayOK]; exact ⟨pu32_layOK p.1, pbPq_layOK 32 p.2⟩) _,
    pu32_layOK _, pbPq_layOK 1568 _, pbPq_layOK 64 _⟩

private theorem optPu32Pb32_layEnc
    (v : (Ty.opt (S := pqAtomicSig) (.prod (PU32 (ℓ := 0) (Pt := Empty)) (PB 32))).denote) :
    layEnc (sEnc (S := pqAtomicSig)) (.opt (.prod pu32Lay (pbPqLay 32))) v =
      (@MainSecurity.instBitCodecOption (UInt32 × Bytes) inferInstance).encode v :=
  PqLay.layEnc_opt_codec (sEnc (S := pqAtomicSig)) (.prod pu32Lay (pbPqLay 32)) inferInstance
    (fun p => by simp only [layEnc, pu32_layEnc, pbPq_layEnc]; rfl) v

private theorem optPu32_layEnc
    (v : (Ty.opt (S := pqAtomicSig) (PU32 (ℓ := 0) (Pt := Empty))).denote) :
    layEnc (sEnc (S := pqAtomicSig)) (.opt pu32Lay) v =
      (@MainSecurity.instBitCodecOption UInt32 inferInstance).encode v :=
  PqLay.layEnc_opt_codec (sEnc (S := pqAtomicSig)) pu32Lay inferInstance pu32_layEnc v

theorem bundle_layEnc (b : PreKeyBundleInput) :
    layEnc (sEnc (S := pqAtomicSig)) bundleLay (bundleV (ℓ := 0) (Pt := Empty) b) =
      BitCodec.encode b := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  delta instBitCodecPreKeyBundleInput
  simp only [bundleLay, bundleV, layEnc, pbPq_layEnc, pu32_layEnc, List.append_assoc]
  rw [optPu32Pb32_layEnc]

theorem hdr_layOK (v : (hdrT (ℓ := 0) (Pt := Empty)).denote) :
    LayOK (sEnc (S := pqAtomicSig)) hdrLay v := by
  simp only [hdrLay, LayOK]
  exact ⟨pbPq_layOK 32 _, pbPq_layOK 32 _, pu32_layOK _,
    layOK_opt_all (sEnc (S := pqAtomicSig)) pu32Lay pu32_layOK _,
    pu32_layOK _, pbPq_layOK 1568 _⟩

theorem hdr_layEnc (h : HandshakeHdr) :
    layEnc (sEnc (S := pqAtomicSig)) hdrLay (hdrV (ℓ := 0) (Pt := Empty) h) =
      BitCodec.encode h := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  delta instBitCodecHandshakeHdr
  simp only [hdrLay, hdrV, layEnc, pbPq_layEnc, pu32_layEnc, List.append_assoc]
  rw [optPu32_layEnc]

theorem preKeyMsg_layOK (v : preKeyMsgT.denote) :
    LayOK (sEnc (S := pqAtomicSig)) preKeyMsgLay v := by
  simp only [preKeyMsgLay, LayOK]
  exact ⟨hdr_layOK v.1, pbPq_layOK 32 v.2.1, pbPq_layOK authMaxWireLen v.2.2.1,
    pbPq_layOK authMaxWireLen v.2.2.2⟩

theorem preKeyMsg_layEnc (m : PreKeyMsg) :
    layEnc (sEnc (S := pqAtomicSig)) preKeyMsgLay (preKeyMsgV m) = BitCodec.encode m := by
  rcases m with ⟨hdr, ephAPk, pq, ct⟩
  delta instBitCodecPreKeyMsg
  simp only [preKeyMsgLay, preKeyMsgV, layEnc, hdr_layEnc, pbPq_layEnc, List.append_assoc]

private theorem layOK_mk_tag {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {T : TagLay t} {v : t.denote} (h : TagOK enc T v) : LayOK enc (.tag T) v := by
  simpa [LayOK] using h

private theorem tagOK_mk_one {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} {v : t.denote} (h : LayOK enc L v) : TagOK enc (.one L) v := by
  simpa [TagOK] using h

private theorem tagOK_mk_inl {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t u : Ty S} {L : Lay t} {T : TagLay u} {a : t.denote} (h : LayOK enc L a) :
    TagOK enc (.cons L T) (.inl a) := by
  simpa [TagOK] using h

private theorem tagOK_mk_inr {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t u : Ty S} {L : Lay t} {T : TagLay u} {b : u.denote} (h : TagOK enc T b) :
    TagOK enc (.cons L T) (.inr b) := by
  simpa [TagOK] using h

theorem sid_layOK (S : Setup) (v : (sidT (ℓ := 0) (Pt := Empty) S).denote) :
    LayOK (sEnc (S := pqAtomicSig)) (sidLay S) v := by
  unfold sidLay
  apply layOK_mk_tag
  rcases v with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩ <;>
    { repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp [LayOK, fin_layOK] }

private theorem encode_unit_eq : BitCodec.encode () = [] := rfl

theorem sid_layEnc (S : Setup) (sid : SessionId S) :
    layEnc (sEnc (S := pqAtomicSig)) (sidLay S) (sidV (ℓ := 0) (Pt := Empty) sid) =
      BitCodec.encode sid := by
  cases sid <;>
    { delta instBitCodecSessionId
      dsimp only [sidLay, sidV]
      rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, fin_layEnc, List.append_assoc]
      try rfl }

/-- Unconditional `LayOK` for `keyIndQLay S`. -/
theorem keyIndQ_layOK (S : Setup) (q : KeyIndQuery S) :
    LayOK (sEnc (S := pqAtomicSig)) (keyIndQLay S) ((pqKeyIndCodec S).qenc q) := by
  unfold keyIndQLay
  apply layOK_mk_tag
  cases q <;>
    { dsimp only [pqKeyIndCodec, keyIndCodec, keyIndQenc]
      repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp [LayOK, fin_layOK, bundle_layOK, hdr_layOK, sid_layOK, pbPq_layOK, unit_layOK] }

/-- **Exact bit equality** `BitCodec.encode q = layEnc sEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc q)`. -/
theorem keyIndQ_layEnc (S : Setup) (q : KeyIndQuery S) :
    BitCodec.encode q =
      layEnc (sEnc (S := pqAtomicSig)) (keyIndQLay S) ((pqKeyIndCodec S).qenc q) := by
  cases q <;>
    { delta instBitCodecKeyIndQuery
      dsimp only [pqKeyIndCodec, keyIndCodec, keyIndQenc, keyIndQLay]
      rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, fin_layEnc, bundle_layEnc, hdr_layEnc, sid_layEnc, pbPq_layEnc,
        unit_layEnc, encode_unit_eq, List.append_nil, List.append_assoc]
      try rfl }

theorem keyIndQLay_noList (S : Setup) : NoListLay (keyIndQLay S) = true := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, NoListLay, NoListTag]
theorem keyIndQLay_noNatList (S : Setup) : NoNatListLay (keyIndQLay S) = true := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, NoNatListLay, NoNatListTag]
theorem keyIndQLay_layWB (S : Setup) : layWB (keyIndQLay S) = 14 := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, layWB, DesCost.tagWB, DesTag.TagLay.depth]
theorem keyIndQLay_layWB_le (S : Setup) : layWB (keyIndQLay S) ≤ 15 := by
  rw [keyIndQLay_layWB]; decide
theorem keyIndQLay_laySlope (S : Setup) : laySlope (keyIndQLay S) = 65 := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, laySlope, DesSlope.tagSlope]
theorem keyIndQLay_layConst (S : Setup) : layConst (keyIndQLay S) = 2023 := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, layConst, DesSlope.tagConst, LeafSpec.Frame.size]
theorem keyIndQLay_layConst_le (S : Setup) : layConst (keyIndQLay S) ≤ 25000 := by
  rw [keyIndQLay_layConst]; decide
theorem keyIndQLay_layMaxK (S : Setup) : layMaxK (keyIndQLay S) = 32 := by
  simp [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay, layMaxK, DesSlope.tagMaxK, DesSlope.frameMaxK]
theorem keyIndQLay_phaseDesLen (S : Setup) : layPhaseDesLen (keyIndQLay S) = 7007 := by
  simp [layPhaseDesLen, keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay,
    DesSlope.finLayGen, pu32Lay, DesSlope.pu32LayGen, unitLay, DesSlope.layDesLenN,
    DesSlope.tagDesLenN, Code.cpFrameLen]
theorem keyIndQLay_phaseDesLen_le (S : Setup) : layPhaseDesLen (keyIndQLay S) ≤ 7100 := by
  rw [keyIndQLay_phaseDesLen]; decide

/-- `ValFitsW` for `(pqKeyIndCodec S).qenc q` whenever `Fits w |BitCodec.encode q|`. -/
theorem keyIndQ_valFitsW_of_fits {S : Setup} {w : Nat} (q : KeyIndQuery S)
    (hf : Fits w (BitCodec.encode q).length) :
    ValFitsW w (sEnc (S := pqAtomicSig)) (keyIndQT (ℓ := 0) (Pt := Empty) S)
      ((pqKeyIndCodec S).qenc q) := by
  rw [keyIndQ_layEnc S q] at hf
  exact valFitsW_of_noNatList _ (keyIndQLay S) (keyIndQLay_noNatList S) _ hf

/-- `ValFitsW` for `(pqKeyIndCodec S).qenc q` under `64 ≤ w` and `|BitCodec.encode q| ≤ cap < 2 ^ 60`. -/
theorem keyIndQ_valFitsW {S : Setup} {w cap : Nat} (_hS : SetupFits32 S) (hw : 64 ≤ w)
    (hcap : cap < 2 ^ 60) (q : KeyIndQuery S) (hq : (BitCodec.encode q).length ≤ cap) :
    ValFitsW w (sEnc (S := pqAtomicSig)) (keyIndQT (ℓ := 0) (Pt := Empty) S)
      ((pqKeyIndCodec S).qenc q) := by
  refine keyIndQ_valFitsW_of_fits q ?_
  unfold Fits
  have h60 : 2 ^ 60 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Unconditional `LayOK` for `authQLay`. -/
theorem authQ_layOK (S : Setup) (q : AuthQuery S) :
    LayOK (sEnc (S := pqAtomicSig)) authQLay ((authCodec S).qenc q) := by
  unfold authQLay
  apply layOK_mk_tag
  cases q <;>
    { dsimp only [authCodec, authQenc]
      repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp [LayOK, bundle_layOK, preKeyMsg_layOK, pbPq_layOK, unit_layOK] }

/-- **Exact bit equality** `BitCodec.encode q = layEnc sEnc authQLay ((authCodec S).qenc q)`. -/
theorem authQ_layEnc (S : Setup) (q : AuthQuery S) :
    BitCodec.encode q =
      layEnc (sEnc (S := pqAtomicSig)) authQLay ((authCodec S).qenc q) := by
  cases q <;>
    { delta instBitCodecAuthQuery
      dsimp only [authCodec, authQenc, authQLay]
      rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, bundle_layEnc, preKeyMsg_layEnc, pbPq_layEnc, unit_layEnc,
        encode_unit_eq, List.append_nil, List.append_assoc]
      try rfl }

theorem authQLay_noList : NoListLay authQLay = true := by
  simp [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen,
    unitLay, NoListLay, NoListTag]
theorem authQLay_layWB : layWB authQLay = 12 := by
  simp [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen,
    unitLay, layWB, DesCost.tagWB, DesTag.TagLay.depth]
theorem authQLay_layWB_le : layWB authQLay ≤ 13 := by rw [authQLay_layWB]; decide
theorem authQLay_laySlope : laySlope authQLay = 65 := by
  simp [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen,
    unitLay, laySlope, DesSlope.tagSlope]
theorem authQLay_layConst : layConst authQLay = 1985 := by
  simp [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen,
    unitLay, layConst, DesSlope.tagConst, LeafSpec.Frame.size]
theorem authQLay_layConst_le : layConst authQLay ≤ 25000 := by rw [authQLay_layConst]; decide
theorem authQLay_layMaxK : layMaxK authQLay = 32 := by
  simp [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen,
    unitLay, layMaxK, DesSlope.tagMaxK, DesSlope.frameMaxK]
theorem authQLay_phaseDesLen : layPhaseDesLen authQLay = 4541 := by
  simp [layPhaseDesLen, authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay,
    DesSlope.pu32LayGen, unitLay, DesSlope.layDesLenN, DesSlope.tagDesLenN, Code.cpFrameLen]
theorem authQLay_phaseDesLen_le : layPhaseDesLen authQLay ≤ 5000 := by
  rw [authQLay_phaseDesLen]; decide

private theorem bundleLay_noNatList : NoNatListLay bundleLay = true := by
  simp [bundleLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen, NoNatListLay]

private theorem preKeyMsgLay_noNatList : NoNatListLay preKeyMsgLay = true := by
  simp [preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen, NoNatListLay]

private theorem fin_fits_of_le32 {N w : Nat} (hN : N ≤ 2 ^ 32) (hw : 64 ≤ w) (u : Fin N) :
    Fits w u.val := by
  unfold Fits
  have h64 : 2 ^ 32 < 2 ^ 64 := by decide
  have hw' : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hu := u.isLt
  omega

local macro "unwrap_authQ_hf" h:ident : tactic =>
  `(tactic| (
    dsimp only [authCodec, authQenc, authQLay] at $h:ident ⊢
    rw [DesTag.layEnc_tag] at $h:ident
    repeat first | rw [DesTag.tagPay_inr] at $h:ident | rw [DesTag.tagPay_inl] at $h:ident | rw [DesTag.tagPay_one] at $h:ident
    simp only [layEnc, pbPq_layEnc, List.length_append] at $h:ident))

private theorem fits_sEnc_pb {w : Nat} {m : ℕ+} {bs : Bytes} (h : Fits w (BitCodec.encode bs).length) :
    ValFitsW w (sEnc (S := pqAtomicSig)) (PB m) bs := h

/-- `ValFitsW` for `(authCodec S).qenc q` under `SetupFits32 S`, `64 ≤ w`, and
`Fits w |BitCodec.encode q|`. -/
theorem authQ_valFitsW_of_fits {S : Setup} {w : Nat} (hS : SetupFits32 S) (hw : 64 ≤ w)
    (q : AuthQuery S) (hf : Fits w (BitCodec.encode q).length) :
    ValFitsW w (sEnc (S := pqAtomicSig)) authQT ((authCodec S).qenc q) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  rw [authQ_layEnc S q] at hf
  cases q with
  | initPrin u | corruptIK u => exact fin_fits_of_le32 hId hw u
  | genSPK u j => exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hRecv hw j⟩
  | genOPK u j o => exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hOpk hw o⟩
  | sendOPK u i b _ _ =>
      unwrap_authQ_hf hf
      exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hSendOpk hw i,
        valFitsW_of_noNatList _ bundleLay bundleLay_noNatList (bundleV b) (fits_mono hf (by omega)),
        fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
  | sendNoOPK u i b _ _ =>
      unwrap_authQ_hf hf
      exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hSendNoOpk hw i,
        valFitsW_of_noNatList _ bundleLay bundleLay_noNatList (bundleV b) (fits_mono hf (by omega)),
        fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
  | recvOPK k j o msg =>
      unwrap_authQ_hf hf
      exact ⟨fin_fits_of_le32 hId hw k, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hOpk hw o,
        valFitsW_of_noNatList _ preKeyMsgLay preKeyMsgLay_noNatList (preKeyMsgV msg) (fits_mono hf (by omega))⟩
  | recvNoOPK k j l msg =>
      unwrap_authQ_hf hf
      exact ⟨fin_fits_of_le32 hId hw k, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hNoOpk hw l,
        valFitsW_of_noNatList _ preKeyMsgLay preKeyMsgLay_noNatList (preKeyMsgV msg) (fits_mono hf (by omega))⟩
  | roQuery _ | registerKey _ => unwrap_authQ_hf hf; exact fits_sEnc_pb (fits_mono hf (by omega))
  | roRootQuery _ _ => unwrap_authQ_hf hf; exact ⟨fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
  | revealDhSecrets => trivial

/-- `ValFitsW` for `(authCodec S).qenc q` under `SetupFits32 S`, `64 ≤ w`, and
`|BitCodec.encode q| ≤ cap < 2 ^ 60`. -/
theorem authQ_valFitsW {S : Setup} {w cap : Nat} (hS : SetupFits32 S) (hw : 64 ≤ w)
    (hcap : cap < 2 ^ 60) (q : AuthQuery S) (hq : (BitCodec.encode q).length ≤ cap) :
    ValFitsW w (sEnc (S := pqAtomicSig)) authQT ((authCodec S).qenc q) := by
  refine authQ_valFitsW_of_fits hS hw q ?_
  unfold Fits
  have h60 : 2 ^ 60 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ## 5. Serializer combinators (`nserConst`, `nserBranch`) and bit-linear `flatSer` time -/

section SerCombinators

theorem regLen_ge13 : 13 ≤ regLen.val := by decide

/-- Bit-linear runtime bound for `flatSer` (no `w` factor and no `NoNatTbl` needed!):
`(flatSer h13 t h π).time v ≤ 48 * |(flatSer h13 t h π).bits v| + tyNodes t * (2 * (|π| + tyNodes t) + 42)`. -/
theorem flatSer_time_bits_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        48 * ((flatSer (w := w) h13 t h π).bits v).length +
          tyNodes t * (2 * (π.length + tyNodes t) + 42)
  | .unit, _, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, π, _ => by have := navCode_length_le π; simp only [flatSer, nserBool, tyNodes, List.length_singleton]; omega
  | .nat, _, π, _ => by have := navCode_length_le π; simp only [flatSer, nserNat, tyNodes]; omega
  | .base _, _, π, _ => by have := navCode_length_le π; simp only [flatSer, nserBase, tyNodes]; omega
  | .opt _, _, π, none => by have := navCode_length_le π; simp only [flatSer, nserOpt, tyNodes, List.length_singleton]; nlinarith
  | .opt t, h, π, some a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 t h (π ++ [false]) a
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserOpt, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, π, v => by
      have ih1 := flatSer_time_bits_le (w := w) h13 t h.1 (π ++ [false]) v.1
      have ih2 := flatSer_time_bits_le (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserProd, List.length_append, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π, .inl a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 t h.1 (π ++ [true]) a
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π, .inr b => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 u h.2 (π ++ [true]) b
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _, _ | .tbl _, h, _, _ => h.elim

/-- Type contains no `.nat`, `.list`, or `.tbl` nodes. -/
@[expose] def NoNatTbl {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool => True
  | .nat | .list _ | .tbl _ => False
  | .opt t => NoNatTbl t
  | .prod t u | .sum t u => NoNatTbl t ∧ NoNatTbl u

private theorem toQueryNoNatTbl {S : Sig} :
    ∀ {t : Ty S}, NoNatTbl t → Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl t
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .nat, h | .list _, h | .tbl _, h => h.elim
  | .opt t, h => toQueryNoNatTbl (t := t) h
  | .prod t u, h | .sum t u, h => ⟨toQueryNoNatTbl (t := t) h.1, toQueryNoNatTbl (t := u) h.2⟩

/-- Tight `24 * |bits|` runtime bound for `.nat`-free `flatSer`:
`(flatSer h13 t h π).time v ≤ 24 * |(flatSer h13 t h π).bits v| + tyNodes t * (2 * (|π| + tyNodes t) + 42)`. -/
theorem flatSer_time_bits_noNat_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S) (h : tyFlat t) (hn : NoNatTbl t) (π : List Bool)
    (v : t.denote) :
    (flatSer (w := w) h13 t h π).time v ≤
      24 * ((flatSer (w := w) h13 t h π).bits v).length +
        tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have hq := PqQuerySer.flatSer_time_bits_noNat_le' (w := w) h13 t h (toQueryNoNatTbl hn) π v
  have hmul : tyNodes t * (2 * (π.length + tyNodes t) + 20) ≤
      tyNodes t * (2 * (π.length + tyNodes t) + 42) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Constant-bits serializer `nserConst` (ignores `v` and emits `bs`; used on unreachable arms). -/
@[expose] def nserConst {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S) (bs : List Bool) (π : List Bool) :
    NSerI w enc lenR t π where
  code o := wrConstSeq lenR bs o
  len := 12 * bs.length
  code_length o := wrConstSeq_length lenR bs o
  qfree o := qfree_wrConstSeq lenR bs o
  bits _ := bs
  time _ := 16 * bs.length
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o _ _ _ _ acc hc := by
    obtain ⟨g, hg⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 bs acc o hc
    exact ⟨g, hg.mono' (fun _ h => h.wrPre) (fun _ _ _ hq => hq) le_rfl⟩

theorem sp_nserConst {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S) (bs : List Bool) (π : List Bool)
    (o : Nat) (ho : o + (nserConst (w := w) (enc := enc) h13 t bs π).len ≤ N) :
    SmallP N ((nserConst (w := w) (enc := enc) h13 t bs π).code o) :=
  sp_wrConstSeq lenR bs o ho

theorem sp_nserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : NSerI w enc lenR t π) (o : Nat)
    (ho : o + (nserPrefixed h13 pre A).len ≤ N)
    (hA : SmallP N (A.code (o + 12 * pre.length))) :
    SmallP N ((nserPrefixed h13 pre A).code o) := by
  simp only [nserPrefixed, smallP_append] at ho ⊢
  exact ⟨sp_wrConstSeq lenR pre o (by omega), hA⟩

@[expose] def nserBranchCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} (π : List Bool)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (o : Nat) :
    List (RAMInstr numRegs) :=
  navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
    (fun o' => B.code o')
    (fun o' => A.code o'))

@[expose] def nserBranchBits {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) :
    (Ty.sum t u).denote → List Bool
  | .inl a => A.bits a
  | .inr b => B.bits b

@[expose] def nserBranchTime {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} (π : List Bool)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) :
    (Ty.sum t u).denote → Nat
  | .inl a => (navCode π).length + 3 + A.time a
  | .inr b => (navCode π).length + 3 + B.time b

theorem nserBranch_ok {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : (Ty.sum t u).denote) (acc : List Bool)
    (hc : BlockAt p o (nserBranchCode π A B o)) :
    ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
      (NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length) g
      (WrPost w lenR acc (nserBranchBits A B v)) (nserBranchTime π A B v) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set oI := o + ((navCode π).length + [RAMInstr.load rT rX].length)
  set oE := oI + 1
  set oT := oI + (B.code oE).length + 2
  have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
    (Pre' := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hLoadPre : ∀ c,
      NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length
        (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    refine ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
      by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
      by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len],
      by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX]⟩
  have finish : ∀ (gI : RAMCfg numRegs → RAMCfg numRegs) (tI : Nat),
      DetB (spec := spec) w M p oI ((B.code oE).length + 2 + (A.code oT).length)
        (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        gI (fun c c' => WrPost w lenR acc (nserBranchBits A B v) c c') tI →
      tI ≤ 2 + (nserBranchTime π A B v - ((navCode π).length + 3)) →
      ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
        (NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length) g
        (WrPost w lenR acc (nserBranchBits A B v)) (nserBranchTime π A B v) := by
    intro gI tI hI htI
    have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
    have hLI' : DetB (spec := spec) w M p (o + (navCode π).length) (1 + (B.len + 2 + A.len))
        (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        _ (WrPost w lenR acc (nserBranchBits A B v)) (nserBranchTime π A B v - (navCode π).length) :=
      DetB.len_eq (hLI.mono' (fun _ h => h) (fun _ _ _ hq => by
        obtain ⟨hl, hm, hr⟩ := hq.2
        exact ⟨hl, by simpa [exec] using hm, fun i i1 i2 i3 i4 i5 i6 i7 => by
          rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]⟩) (by cases v <;> dsimp [nserBranchTime] at htI ⊢ <;> omega))
        (by simp [A.code_length, B.code_length])
    exact ⟨_, (det_after_navSer h13 hnav hLI').mono' (fun _ h => h) (fun _ _ _ q => q)
      (by cases v <;> dsimp [nserBranchTime] <;> omega)⟩
  cases v with
  | inl a =>
      obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p oT hb H R a acc hT
      have h2' := (DetB.len_eq h2 (A.code_length oT).symm).mono'
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length)
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ q => q) le_rfl
      have hI := det_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h2' (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero]) (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm rfl hq) le_rfl)
        (by dsimp [nserBranchTime]; omega)
  | inr b =>
      obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p oE hb H R b acc hE
      have h2' := (DetB.len_eq h2 (B.code_length oE).symm).mono'
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length)
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ q => q) le_rfl
      have hI := det_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h2' (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero]) (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm (goto_data _ _) hq) le_rfl)
        (by dsimp [nserBranchTime]; omega)

/-- Tag-less sum branch dispatcher `nserBranch`: inspects the sum tag at `navFrom mem R π` and
dispatches to `A` (`.inl`) or `B` (`.inr`) **without** emitting a leading sum bit (so constructor
indices `BitCodec.encode (k : Nat)` can be emitted inside each arm via `nserPrefixed`). -/
@[expose] def nserBranch {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) :
    NSerI w enc lenR (.sum t u) π :=
  NSerI.mk
    (nserBranchCode π A B)
    ((navCode π).length + (1 + (B.len + 2 + A.len)))
    (fun _ => by simp [nserBranchCode, iteC, A.code_length, B.code_length]; omega)
    (fun _ => (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
      (fun _ => B.qfree _) (fun _ => A.qfree _))))
    (nserBranchBits A B)
    (nserBranchTime π A B)
    (fun v => by cases v with
      | inl a => have := A.bits_le_time a; dsimp [nserBranchBits, nserBranchTime]; omega
      | inr b => have := B.bits_le_time b; dsimp [nserBranchBits, nserBranchTime]; omega)
    (fun M p o hb H R v acc hc => nserBranch_ok h13 A B M p o hb H R v acc hc)

@[simp] theorem nserBranch_code {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (o : Nat) :
    (nserBranch h13 A B).code o = nserBranchCode π A B o := rfl

@[simp] theorem nserBranch_len {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) :
    (nserBranch h13 A B).len = (navCode π).length + (1 + (B.len + 2 + A.len)) := rfl

@[simp] theorem nserBranch_bits_inl {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (a : t.denote) :
    (nserBranch h13 A B).bits (.inl a) = A.bits a := rfl

@[simp] theorem nserBranch_bits_inr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (b : u.denote) :
    (nserBranch h13 A B).bits (.inr b) = B.bits b := rfl

@[simp] theorem nserBranch_time_inl {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (a : t.denote) :
    (nserBranch h13 A B).time (.inl a) = (navCode π).length + 3 + A.time a := rfl

@[simp] theorem nserBranch_time_inr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) (b : u.denote) :
    (nserBranch h13 A B).time (.inr b) = (navCode π).length + 3 + B.time b := rfl

theorem sp_nserBranch {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (nserBranch h13 A B).len ≤ N) :
    SmallP N ((nserBranch h13 A B).code o) := by
  rw [nserBranch_len] at ho
  rw [nserBranch_code]
  unfold nserBranchCode
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  exact sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
    (hB _ (by omega)) (hA _ (by omega))

theorem sp_nserSum {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (nserSum h13 A B).len ≤ N) :
    SmallP N ((nserSum h13 A B).code o) := by
  simp only [nserSum] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  refine sp_iteC (lE := 12 + B.len) (lT := 12 + A.len)
    (by simp [Code.wrConst_length, B.code_length])
    (by simp [Code.wrConst_length, A.code_length]) (by omega) ?_ ?_
  · rw [smallP_append]
    exact ⟨PqQuerySer.sp_wrConst lenR true (by omega), hB _ (by omega)⟩
  · rw [smallP_append]
    exact ⟨PqQuerySer.sp_wrConst lenR false (by omega), hA _ (by omega)⟩

end SerCombinators

/-! ## 6. Simple boundary output serializers (`Unit`, `Bool`, `PB k`, pairs, triples) -/

section SimpleSer

@[expose] def unitSer (w : Nat) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen .unit π :=
  flatSer regLen_ge13 .unit trivial π

@[expose] def boolSer (w : Nat) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen .bool π :=
  flatSer regLen_ge13 .bool trivial π

@[expose] def pbSer (w : Nat) (k : ℕ+) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen (PB k) π :=
  flatSer regLen_ge13 (PB k) trivial π

@[expose] def pbPairSer (w : Nat) (a b : ℕ+) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen (.prod (PB a) (PB b)) π :=
  flatSer regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π

@[expose] def pbTripleSer (w : Nat) (a b c : ℕ+) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen (.prod (PB a) (.prod (PB b) (PB c))) π :=
  flatSer regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π

@[simp] theorem unitSer_bits (w : Nat) (π : List Bool) (u : Unit) :
    (unitSer w π).bits u = BitCodec.encode u := rfl

@[simp] theorem boolSer_bits (w : Nat) (π : List Bool) (b : Bool) :
    (boolSer w π).bits b = BitCodec.encode b := rfl

@[simp] theorem pbSer_bits (w : Nat) (k : ℕ+) (π : List Bool) (x : Bytes) :
    (pbSer w k π).bits x = BitCodec.encode x := rfl

@[simp] theorem pbPairSer_bits (w : Nat) (a b : ℕ+) (π : List Bool) (x : Bytes × Bytes) :
    (pbPairSer w a b π).bits x = BitCodec.encode x := rfl

@[simp] theorem pbTripleSer_bits (w : Nat) (a b c : ℕ+) (π : List Bool)
    (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c π).bits x = BitCodec.encode x := rfl

theorem pbSer_time_le (w : Nat) (k : ℕ+) (x : Bytes) :
    (pbSer w k []).time x ≤ 24 * (BitCodec.encode x).length + 44 := by
  rw [← pbSer_bits w k [] x]
  simpa [pbSer, tyNodes] using
    flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial trivial [] x

theorem pbPairSer_time_le (w : Nat) (a b : ℕ+) (x : Bytes × Bytes) :
    (pbPairSer w a b []).time x ≤ 24 * (BitCodec.encode x).length + 144 := by
  rw [← pbPairSer_bits w a b [] x]
  simpa [pbPairSer, tyNodes] using
    flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (.prod (PB a) (PB b))
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ [] x

theorem pbTripleSer_time_le (w : Nat) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c []).time x ≤ 24 * (BitCodec.encode x).length + 260 := by
  rw [← pbTripleSer_bits w a b c [] x]
  simpa [pbTripleSer, tyNodes] using
    flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13
      (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩
      ⟨trivial, trivial, trivial⟩ [] x

end SimpleSer

/-! ## 7. Game response serializers (`keyIndRSer`, `authRSer`) and 2-stage `preSumSer` -/

section RespSer

/-- Excludes constructor 9 (`.dhSecretsResp`) of `keyIndRT`. -/
@[expose] def NoDhSecretsKeyInd : (keyIndRT (ℓ := 0) (Pt := Empty)).denote → Prop
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | _ => True

theorem noDhSecretsKeyInd_of_avoidsDh (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote)
    (h : AvoidsDhSecrets (keyIndRT (ℓ := 0) (Pt := Empty)) v) : NoDhSecretsKeyInd v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | trivial | simp +decide [AvoidsDhSecrets, PB] at h

/-- Excludes constructor 11 (`.dhSecretsResp`) of `authRT`. -/
@[expose] def NoDhSecretsAuth : authRT.denote → Prop
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))))) => False
  | _ => True

theorem noDhSecretsAuth_of_avoidsDh (v : authRT.denote)
    (h : AvoidsDhSecrets authRT v) : NoDhSecretsAuth v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | trivial | simp +decide [AvoidsDhSecrets, PB] at h

/-- Prefixed flat arm serializer helper: emits `BitCodec.encode idx ++ flatSer t`. -/
@[expose] def idxFlatArm (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) {π : List Bool} :
    NSerI w (sEnc (S := pqAtomicSig)) regLen t π :=
  nserPrefixed regLen_ge13 (BitCodec.encode idx) (flatSer regLen_ge13 t ht π)

theorem sp_idxFlatArm {w N : Nat} (idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) {π : List Bool}
    (o : Nat) (ho : o + (idxFlatArm w idx t ht (π := π)).len ≤ N) :
    SmallP N ((idxFlatArm w idx t ht (π := π)).code o) := by
  simp only [idxFlatArm, nserPrefixed] at ho
  exact sp_nserPrefixed regLen_ge13 (BitCodec.encode idx) (flatSer regLen_ge13 t ht π) o ho
    (sp_flatSer regLen_ge13 t ht π _ (by omega))

theorem idxFlatArm_noNat_time_le (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t)
    (hn : NoNatTbl t) (π : List Bool) (v : t.denote) :
    (idxFlatArm w idx t ht (π := π)).time v ≤
      24 * ((idxFlatArm w idx t ht (π := π)).bits v).length +
        tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have h := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 t ht hn π v
  simp only [idxFlatArm, nserPrefixed, List.length_append]
  omega

theorem idxFlatArm_time_le (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool)
    (v : t.denote) :
    (idxFlatArm w idx t ht (π := π)).time v ≤
      48 * ((idxFlatArm w idx t ht (π := π)).bits v).length +
        tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have h := flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13 t ht π v
  simp only [idxFlatArm, nserPrefixed, List.length_append]
  omega

private theorem bundle_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat (bundleT (ℓ := 0) (Pt := Empty)))
    (v : (bundleT (ℓ := 0) (Pt := Empty)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (bundleT (ℓ := 0) (Pt := Empty)) ht π).bits v =
      BitCodec.encode (bundleOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> (delta instBitCodecPreKeyBundleInput; simp [bundleOfV, List.append_assoc])

private theorem hdr_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat (hdrT (ℓ := 0) (Pt := Empty)))
    (v : (hdrT (ℓ := 0) (Pt := Empty)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (hdrT (ℓ := 0) (Pt := Empty)) ht π).bits v =
      BitCodec.encode (hdrOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _ | _, _, _⟩ <;> (delta instBitCodecHandshakeHdr; simp [hdrOfV, List.append_assoc])

private theorem drKey_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat (drKeyT (ℓ := 0) (Pt := Empty)))
    (v : (drKeyT (ℓ := 0) (Pt := Empty)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (drKeyT (ℓ := 0) (Pt := Empty)) ht π).bits v =
      BitCodec.encode (drKeyOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _⟩; delta instBitCodecDRKey; simp [drKeyOfV, List.append_assoc]

private theorem preKeyMsg_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat preKeyMsgT)
    (v : preKeyMsgT.denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 preKeyMsgT ht π).bits v =
      BitCodec.encode (preKeyMsgOfV v) := by
  rcases v with ⟨h, eph, pq, ct⟩
  have hh := hdr_flat_bits w (π ++ [false]) ht.1 h
  delta instBitCodecPreKeyMsg
  change (flatSer (w := w) regLen_ge13 (hdrT (ℓ := 0) (Pt := Empty)) ht.1 (π ++ [false])).bits h ++
    (BitCodec.encode eph ++ (BitCodec.encode pq ++ BitCodec.encode ct)) = _
  rw [hh]; simp [preKeyMsgOfV, List.append_assoc]

theorem tyFlat_pb2 : tyFlat (S := pqAtomicSig) (.prod (PB 32) (PB 32)) :=
  ⟨trivial, trivial⟩
theorem tyFlat_bundle : tyFlat (bundleT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem tyFlat_hdr : tyFlat (hdrT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem tyFlat_drKey : tyFlat (drKeyT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial⟩
theorem tyFlat_pkm : tyFlat preKeyMsgT :=
  ⟨tyFlat_hdr, trivial, trivial, trivial⟩
theorem tyFlat_auth6 :
    tyFlat (.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) :=
  ⟨tyFlat_drKey, trivial, trivial, tyFlat_pkm⟩
theorem tyFlat_auth8 :
    tyFlat (.prod (drKeyT (ℓ := 0) (Pt := Empty))
      (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) :=
  ⟨tyFlat_drKey, trivial, trivial, trivial⟩

theorem noNat_pb2 : NoNatTbl (S := pqAtomicSig) (.prod (PB 32) (PB 32)) :=
  ⟨trivial, trivial⟩
theorem noNat_bundle : NoNatTbl (bundleT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem noNat_hdr : NoNatTbl (hdrT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem noNat_drKey : NoNatTbl (drKeyT (ℓ := 0) (Pt := Empty)) :=
  ⟨trivial, trivial, trivial⟩
theorem noNat_pkm : NoNatTbl preKeyMsgT :=
  ⟨noNat_hdr, trivial, trivial, trivial⟩
theorem noNat_auth6 :
    NoNatTbl (.prod (drKeyT (ℓ := 0) (Pt := Empty))
      (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) :=
  ⟨noNat_drKey, trivial, trivial, noNat_pkm⟩
theorem noNat_auth8 :
    NoNatTbl (.prod (drKeyT (ℓ := 0) (Pt := Empty))
      (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) :=
  ⟨noNat_drKey, trivial, trivial, trivial⟩

/-- Native exact-bit serializer for `keyIndRT = (pqKeyIndCodec S).R` at path `π`. -/
@[expose] def keyIndRSer (w : Nat) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen (keyIndRT (ℓ := 0) (Pt := Empty)) π :=
  nserBranch regLen_ge13
    (idxFlatArm w 0 .unit trivial)
    (nserBranch regLen_ge13
      (idxFlatArm w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2)
      (nserBranch regLen_ge13
        (idxFlatArm w 2 (PB 32) trivial)
        (nserBranch regLen_ge13
          (idxFlatArm w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2)
          (nserBranch regLen_ge13
            (idxFlatArm w 4 (bundleT (ℓ := 0) (Pt := Empty)) tyFlat_bundle)
            (nserBranch regLen_ge13
              (idxFlatArm w 5 (hdrT (ℓ := 0) (Pt := Empty)) tyFlat_hdr)
              (nserBranch regLen_ge13
                (idxFlatArm w 6 (.prod (drKeyT (ℓ := 0) (Pt := Empty))
                  (hdrT (ℓ := 0) (Pt := Empty))) ⟨tyFlat_drKey, tyFlat_hdr⟩)
                (nserBranch regLen_ge13
                  (idxFlatArm w 7 .unit trivial)
                  (nserBranch regLen_ge13
                    (idxFlatArm w 8 (drKeyT (ℓ := 0) (Pt := Empty)) tyFlat_drKey)
                    (nserBranch regLen_ge13
                      (nserConst regLen_ge13 (dhSecretsT (ℓ := 0) (Pt := Empty))
                        (BitCodec.encode (0 : Nat)) _)
                      (idxFlatArm w 10 (PB 32) trivial))))))))))

private theorem nserBranch_time_le_of {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {P : (Ty.sum t u).denote → Prop} {C : Nat}
    (hA : ∀ a, P (.inl a) → A.time a ≤ 24 * (A.bits a).length + (C - (2 * π.length + 4)))
    (hB : ∀ b, P (.inr b) → B.time b ≤ 24 * (B.bits b).length + (C - (2 * π.length + 4)))
    (hC : 2 * π.length + 4 ≤ C) :
    ∀ v, P v → (nserBranch h13 A B).time v ≤ 24 * ((nserBranch h13 A B).bits v).length + C := by
  have hn := navCode_length_le π
  rintro (a | b) hv
  · have := hA a hv; dsimp only [nserBranch, nserBranchBits, nserBranchTime]; omega
  · have := hB b hv; dsimp only [nserBranch, nserBranchBits, nserBranchTime]; omega

private theorem idxFlatArm_noNat_time_le_of {w idx C : Nat} (t : Ty pqAtomicSig) (ht : tyFlat t)
    (hn : NoNatTbl t) {π : List Bool} {P : t.denote → Prop}
    (hC : tyNodes t * (2 * (π.length + tyNodes t) + 42) ≤ C) :
    ∀ v, P v → (idxFlatArm w idx t ht (π := π)).time v ≤
      24 * ((idxFlatArm w idx t ht (π := π)).bits v).length + C := fun v _ =>
  le_trans (idxFlatArm_noNat_time_le w idx t ht hn π v) (by omega)

/-- **Exact bit equality for `keyIndRSer`** on all `NoDhSecretsKeyInd` values! -/
theorem keyIndRSer_bits (w : Nat) (π : List Bool) {S : Setup} (q : KeyIndQuery S)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : NoDhSecretsKeyInd v) :
    (keyIndRSer w π).bits v = BitCodec.encode ((pqKeyIndCodec S).rdec q v) := by
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨dk, hdr⟩ | ⟨⟩ | _ | _ | _
  all_goals first
    | exact hv.elim
    | rfl
    | (delta instBitCodecKeyIndResponse
       dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits,
         idxFlatArm, nserPrefixed, flatSer, nserUnit, nserProd, nserBase, sEnc]
       first | (simp only [List.append_nil]; done) | (simp only [List.append_assoc]; done))
    | (delta instBitCodecKeyIndResponse
       dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]
       first | (rw [bundle_flat_bits]; done) | (rw [hdr_flat_bits]; done) | (rw [drKey_flat_bits]; done))
    | skip
  delta instBitCodecKeyIndResponse
  dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits,
    idxFlatArm, nserPrefixed, flatSer, nserProd]
  change BitCodec.encode (6 : Nat) ++
    ((flatSer regLen_ge13 (drKeyT (ℓ := 0) (Pt := Empty)) tyFlat_drKey _).bits dk ++
     (flatSer regLen_ge13 (hdrT (ℓ := 0) (Pt := Empty)) tyFlat_hdr _).bits hdr) = _
  rw [drKey_flat_bits, hdr_flat_bits, List.append_assoc]

/-- **Linear step bound for `keyIndRSer`**: `time v ≤ 24 * |encode (rdec q v)| + 4000`
(even at path `π = [true]` for 2-stage `handlePre`, whenever `π.length ≤ 2`)! -/
theorem keyIndRSer_time_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : KeyIndQuery S) {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : NoDhSecretsKeyInd v) :
    (keyIndRSer w π).time v ≤
      24 * (BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length + 4000 := by
  rw [← keyIndRSer_bits w π q hv]
  revert v hv; unfold keyIndRSer
  repeat' (apply nserBranch_time_le_of regLen_ge13 _ _ ?_ ?_ (by simp; omega))
  all_goals first
    | (intro _ h; exact h.elim)
    | (apply idxFlatArm_noNat_time_le_of _ _ (by first | exact trivial | exact noNat_pb2 | exact noNat_bundle | exact noNat_hdr | exact noNat_drKey | exact ⟨noNat_drKey, noNat_hdr⟩)
       try dsimp only [bundleT, hdrT, drKeyT]
       simp only [tyNodes, List.length_append, List.length_singleton]; omega)

theorem sp_keyIndRSer {w N : Nat} (π : List Bool) (o : Nat)
    (ho : o + (keyIndRSer w π).len ≤ N) :
    SmallP N ((keyIndRSer w π).code o) := by
  revert o ho; unfold keyIndRSer
  repeat (first
    | refine sp_nserBranch regLen_ge13 _ _ (sp_idxFlatArm _ _ _) ?_
    | refine sp_nserBranch regLen_ge13 _ _ (sp_nserConst regLen_ge13 _ _ _) ?_
    | exact sp_idxFlatArm _ _ _)

/-- Native exact-bit serializer for `authRT = (authCodec S).R` at path `π`. -/
@[expose] def authRSer (w : Nat) (π : List Bool := []) :
    NSerI w (sEnc (S := pqAtomicSig)) regLen authRT π :=
  nserBranch regLen_ge13
    (idxFlatArm w 0 .unit trivial)
    (nserBranch regLen_ge13
      (idxFlatArm w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2)
      (nserBranch regLen_ge13
        (idxFlatArm w 2 (PB 32) trivial)
        (nserBranch regLen_ge13
          (idxFlatArm w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2)
          (nserBranch regLen_ge13
            (idxFlatArm w 4 (bundleT (ℓ := 0) (Pt := Empty)) tyFlat_bundle)
            (nserBranch regLen_ge13
              (idxFlatArm w 5 preKeyMsgT tyFlat_pkm)
              (nserBranch regLen_ge13
                (idxFlatArm w 6 (.prod (drKeyT (ℓ := 0) (Pt := Empty))
                  (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) tyFlat_auth6)
                (nserBranch regLen_ge13
                  (idxFlatArm w 7 .unit trivial)
                  (nserBranch regLen_ge13
                    (idxFlatArm w 8 (.prod (drKeyT (ℓ := 0) (Pt := Empty))
                      (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) tyFlat_auth8)
                    (nserBranch regLen_ge13
                      (idxFlatArm w 9 (drKeyT (ℓ := 0) (Pt := Empty)) tyFlat_drKey)
                      (nserBranch regLen_ge13
                        (idxFlatArm w 10 (.prod (PB 32) (PB 32)) tyFlat_pb2)
                        (nserConst regLen_ge13 (dhSecretsT (ℓ := 0) (Pt := Empty))
                          (BitCodec.encode (0 : Nat)) _)))))))))))

/-- **Exact bit equality for `authRSer`** on all `NoDhSecretsAuth` values! -/
theorem authRSer_bits (w : Nat) (π : List Bool) {S : Setup} (q : AuthQuery S)
    {v : authRT.denote} (hv : NoDhSecretsAuth v) :
    (authRSer w π).bits v = BitCodec.encode ((authCodec S).rdec q v) := by
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨dk, rk, ck, msg⟩ | ⟨⟩ |
      ⟨dk, rk, ck, pt⟩ | _ | ⟨_, _⟩ | _
  all_goals first
    | exact hv.elim
    | rfl
    | (delta instBitCodecAuthResponse
       dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits,
         idxFlatArm, nserPrefixed, flatSer, nserUnit, nserProd, nserBase, sEnc]
       first | (simp only [List.append_nil]; done) | (simp only [List.append_assoc]; done))
    | (delta instBitCodecAuthResponse
       dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]
       first | (rw [bundle_flat_bits]; done) | (rw [preKeyMsg_flat_bits]; done) | (rw [drKey_flat_bits]; done))
    | skip
  · rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;>
      · dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm,
          nserPrefixed, flatSer, nserProd, nserOpt, nserBase, sEnc, drKeyOfV, preKeyMsgOfV, hdrOfV]
        delta instBitCodecAuthResponse; dsimp only [SignalPqxdh.NativeCodecs.enc]
        delta instBitCodecDRKey instBitCodecPreKeyMsg instBitCodecHandshakeHdr
        have h0 : BitCodec.encode (none : Option UInt32) = [false] := rfl
        have h1 : ∀ o : UInt32, BitCodec.encode (some o) = true :: BitCodec.encode o := fun _ => rfl
        simp only [SignalPqxdh.NativeCodecs.enc, List.append_assoc]
        first | simp only [h0] | simp only [h1]
  · dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm,
      nserPrefixed, flatSer, nserProd, nserBase, sEnc, drKeyOfV]
    delta instBitCodecAuthResponse; dsimp only [SignalPqxdh.NativeCodecs.enc]
    delta instBitCodecDRKey; simp [SignalPqxdh.NativeCodecs.enc, List.append_assoc]

/-- **Linear step bound for `authRSer`**: `time v ≤ 24 * |encode (rdec q v)| + 5000`
(even at path `π = [true]` for 2-stage `handlePre`, whenever `π.length ≤ 2`)! -/
theorem authRSer_time_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : AuthQuery S) {v : authRT.denote} (hv : NoDhSecretsAuth v) :
    (authRSer w π).time v ≤
      24 * (BitCodec.encode ((authCodec S).rdec q v)).length + 5000 := by
  rw [← authRSer_bits w π q hv]
  revert v hv; unfold authRSer
  repeat' (apply nserBranch_time_le_of regLen_ge13 _ _ ?_ ?_ (by simp; omega))
  all_goals first
    | (intro _ h; exact h.elim)
    | (apply idxFlatArm_noNat_time_le_of _ _ (by first | exact trivial | exact noNat_pb2 | exact noNat_bundle | exact noNat_pkm | exact noNat_auth6 | exact noNat_auth8 | exact noNat_drKey)
       try dsimp only [bundleT, preKeyMsgT, hdrT, drKeyT]
       simp only [tyNodes, List.length_append, List.length_singleton]; omega)

/-- **Exact worst-case `authRSer` step bound under `authAnsCap = 2 ^ 23`** (even if all 8 fixed/SPQR
blob fields in `sendUnfreshResp` had bit-length `2 ^ 23` alongside `ct` of bit-length `≤ n + 2048`):
`30 + (authRSer w π).time v ≤ 24 * n + 1610700000 ≤ 26 * (n + 1) + 3400000000` (`> 2.11×` slack;
and `≤ 24 * n + 410000000`, `> 8.2×` slack, under `auPTagCapG`). -/
theorem authRSer_worstCase_ansCap23_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : AuthQuery S) {n : Nat} {v : authRT.denote} (hv : NoDhSecretsAuth v)
    (hr : (BitCodec.encode ((authCodec S).rdec q v)).length ≤ n + 8 * 2 ^ 23 + 2048) :
    30 + (authRSer w π).time v ≤ 24 * n + 1610700000 ∧
      24 * n + 1610700000 ≤ 26 * (n + 1) + 3400000000 := by
  have := authRSer_time_le w hπ q hv; exact ⟨by omega, by omega⟩

theorem sp_authRSer {w N : Nat} (π : List Bool) (o : Nat)
    (ho : o + (authRSer w π).len ≤ N) :
    SmallP N ((authRSer w π).code o) := by
  revert o ho; unfold authRSer
  repeat (first
    | refine sp_nserBranch regLen_ge13 _ _ (sp_idxFlatArm _ _ _) ?_
    | exact sp_nserConst regLen_ge13 _ _ _)

/-- 2-stage `handlePre` output serializer `.sum R ch`: emits `false :: rSer.bits r` on `.inl r`
and `true :: chSer.bits c` on `.inr c` (matching `TwoStage.PreRel` directly with zero shifting!). -/
@[expose] def preSumSer {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {rt ch : Ty S} (rSer : NSerI w enc regLen rt [true])
    (chSer : NSerI w enc regLen ch [true]) : NSerI w enc regLen (.sum rt ch) [] :=
  nserSum regLen_ge13 rSer chSer

@[simp] theorem preSumSer_bits_inl {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {rt ch : Ty S} (rSer : NSerI w enc regLen rt [true]) (chSer : NSerI w enc regLen ch [true])
    (r : rt.denote) :
    (preSumSer rSer chSer).bits (.inl r) = false :: rSer.bits r := rfl

@[simp] theorem preSumSer_bits_inr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {rt ch : Ty S} (rSer : NSerI w enc regLen rt [true]) (chSer : NSerI w enc regLen ch [true])
    (c : ch.denote) :
    (preSumSer rSer chSer).bits (.inr c) = true :: chSer.bits c := rfl

private def flatSerLenB {S : Sig} : Ty S → Nat → Nat
  | .unit, _ => 0
  | .bool, d => 2 * d + 29
  | .nat, d => 2 * d + 85
  | .base _, d => 2 * d + 30
  | .opt t, d => 2 * d + 28 + flatSerLenB t (d + 1)
  | .prod t u, d => flatSerLenB t (d + 1) + flatSerLenB u (d + 1)
  | .sum t u, d => 2 * d + 28 + flatSerLenB t (d + 1) + flatSerLenB u (d + 1)
  | .list _, _ | .tbl _, _ => 0

private theorem flatSer_len_le_B {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t) (π : List Bool),
      (flatSer (w := w) h13 t ht π).len ≤ flatSerLenB t π.length
  | .unit, _, _ => le_rfl
  | .bool, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, flatSerLenB]; omega
  | .nat, _, π => by have := navCode_length_le π; simp only [flatSer, nserNat, flatSerLenB]; omega
  | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBase, flatSerLenB]; omega
  | .opt t, ht, π => by
      have hn := navCode_length_le π; have ih := flatSer_len_le_B (w := w) h13 t ht (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, flatSerLenB]; omega
  | .prod t u, ht, π => by
      have ih1 := flatSer_len_le_B (w := w) h13 t ht.1 (π ++ [false])
      have ih2 := flatSer_len_le_B (w := w) h13 u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserProd, flatSerLenB]; omega
  | .sum t u, ht, π => by
      have hn := navCode_length_le π
      have ih1 := flatSer_len_le_B (w := w) h13 t ht.1 (π ++ [true])
      have ih2 := flatSer_len_le_B (w := w) h13 u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserSum, flatSerLenB]; omega
  | .list _, ht, _ | .tbl _, ht, _ => ht.elim

private theorem encode_nat_lt16_len {n : Nat} (hn : n < 16) : (BitCodec.encode n).length ≤ 10 := by
  rw [BitsWr.encodeNat_length]
  have : (MainSecurity.natToBits n).length ≤ 4 := by interval_cases n <;> simp [MainSecurity.natToBits]
  omega

private theorem idxFlatArm_len_le_B (w idx : Nat) (t : Ty pqAtomicSig)
    (ht : tyFlat t) (π : List Bool) (hidx : idx < 16) :
    (idxFlatArm w idx t ht (π := π)).len ≤ 120 + flatSerLenB t π.length := by
  have h := flatSer_len_le_B (S := pqAtomicSig) (w := w) regLen_ge13 t ht π
  have hi := encode_nat_lt16_len hidx
  simp only [idxFlatArm, nserPrefixed]; omega

private theorem nserBranch_len_le {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {la lb : Nat} (ha : A.len ≤ la) (hb : B.len ≤ lb) :
    (nserBranch h13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have hn := navCode_length_le π
  rw [nserBranch_len]; omega

private theorem keyIndRSer_len_le_of (w : Nat) {π : List Bool} (hπ : π.length ≤ 1) :
    (keyIndRSer w π).len ≤ 3500 := by
  have e0 := encode_nat_lt16_len (show (0 : Nat) < 16 by omega)
  apply le_trans
  · unfold keyIndRSer
    repeat' (first | apply nserBranch_len_le | (apply idxFlatArm_len_le_B; decide) | exact le_refl _)
  · simp [nserConst, flatSerLenB]; omega

private theorem authRSer_len_le_of (w : Nat) {π : List Bool} (hπ : π.length ≤ 1) :
    (authRSer w π).len ≤ 4800 := by
  have e0 := encode_nat_lt16_len (show (0 : Nat) < 16 by omega)
  apply le_trans
  · unfold authRSer
    repeat' (first | apply nserBranch_len_le | (apply idxFlatArm_len_le_B; decide) | exact le_refl _)
  · simp [nserConst, flatSerLenB]; omega

theorem keyIndRSer_root_len_le (w : Nat) : (keyIndRSer w []).len ≤ 3500 :=
  keyIndRSer_len_le_of w (by simp)
theorem keyIndRSer_pre_len_le (w : Nat) : (keyIndRSer w [true]).len ≤ 3500 :=
  keyIndRSer_len_le_of w (by simp)
theorem authRSer_root_len_le (w : Nat) : (authRSer w []).len ≤ 4800 :=
  authRSer_len_le_of w (by simp)
theorem authRSer_pre_len_le (w : Nat) : (authRSer w [true]).len ≤ 4800 :=
  authRSer_len_le_of w (by simp)

end RespSer

end Computational.Proofs.WordRAM.Native.PqPhaseLaySer
