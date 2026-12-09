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
public import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound  -- proof-setup: allow-public-import BaseCodec, WireSchema, CodecBundle appear in public signatures
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM

/-! # Native layouts, `CodecBundle` schemas, and exact-bit serializers for PQXDH boundary types -/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec WireCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits nativeWire)
open ReductionDsl (Sig Ty SigCodec pqAtomicSig PB PU32 FinT bundleT bundleV bundleOfV hdrT hdrV hdrOfV
  drKeyT drKeyOfV sidT sidV keyIndQT keyIndRT keyIndQenc keyIndRdec keyIndCodec pqKeyIndCodec dhSecretsT)
open SignalPqxdh (Setup SetupFits32 Bytes PreKeyBundleInput HandshakeHdr PreKeyMsg SessionId KeyIndQuery
  KeyIndResponse AuthQuery AuthResponse authMaxWireLen authMaxMsgLen)
open SignalPqxdh.NativeCodecs (instBitCodecDRKey instBitCodecPreKeyBundleInput instBitCodecHandshakeHdr
  instBitCodecPreKeyMsg instBitCodecSessionId instBitCodecKeyIndQuery instBitCodecKeyIndResponse
  instBitCodecAuthQuery instBitCodecAuthResponse)
open SignalPqxdh.Costed (preKeyMsgT preKeyMsgV preKeyMsgOfV authQT authRT authQenc authRdec authCodec)
open SignalPqxdh.Security.RAM (keyIndGame authGame)

namespace Computational.Proofs.WordRAM.Native.PqPhaseLaySer

open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs)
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
  wrConstSeq_ok wrPost_data det_after_navSer NSerPre NSerI nserPrefixed nserUnit nserBool nserNat
  nserBase nserProd nserOpt nserSum)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay pb_layOK layOK_opt_all)
open Computational.Proofs.WordRAM.Native.DesCost (layWB)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay NoListTag laySlope layConst layMaxK
  layPhaseDesLen finLay fin_layEnc fin_layOK pu32Lay pu32_layEnc pu32_layOK)
open Computational.Proofs.WordRAM.Native.PqQuerySer (tyNodes_pos flatSer flatSer_bits sp_flatSer
  sp_iteC sp_navCode sp_wrConstSeq)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes lawful_keyIndResponse
  lawful_authResponse)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema TagSchema)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Sound (CodecBundle)

local notation "RIs" => List (RAMInstr numRegs)
local notation "RCfg" => RAMCfg numRegs
local notation "RProg" => RAMProgram numRegs
local notation "bEnc" => BitCodec.encode
local notation "pqEnc" => sEnc (S := pqAtomicSig)
local notation "BT" => bundleT (ℓ := 0) (Pt := Empty)
local notation "HT" => hdrT (ℓ := 0) (Pt := Empty)
local notation "DKT" => drKeyT (ℓ := 0) (Pt := Empty)
local notation "KQT" => keyIndQT (ℓ := 0) (Pt := Empty)
local notation "KRT" => keyIndRT (ℓ := 0) (Pt := Empty)
set_option quotPrecheck false in
local notation "EncFn" S => (b : Sig.Base S) → Sig.den S b → List Bool

/-! ## 1. `pqBaseCodec : BaseCodec pqAtomicSig` and Wire Helpers -/

@[expose] def pqBaseCodec : BaseCodec pqAtomicSig :=
  BaseCodec.ofSigCodec pqAtomicSig (DslBitCodecProofs.atomicSig_lawful 0 Empty fun e => e.elim)

private theorem lawful_unit : LawfulBitCodec Unit := fun u _ => by cases u; rfl

theorem nativeWire_decodeOut_encode {α : Type} [BitCodec α] (h : LawfulBitCodec α) (d x : α) :
    (nativeWire d).decodeOut (bEnc x) = x := by
  unfold WireCodec.decodeOut nativeWire; dsimp only
  have hx := h x []; rw [List.append_nil] at hx; rw [hx]

@[simp] theorem nativeWire_unit_decodeOut (d x : Unit) : (nativeWire d).decodeOut (bEnc x) = x :=
  nativeWire_decodeOut_encode lawful_unit d x
@[simp] theorem nativeWire_bytes_decodeOut (d x : Bytes) : (nativeWire d).decodeOut (bEnc x) = x :=
  nativeWire_decodeOut_encode lawful_bytes d x
@[simp] theorem nativeWire_bytesPair_decodeOut (d x : Bytes × Bytes) :
    (nativeWire d).decodeOut (bEnc x) = x :=
  nativeWire_decodeOut_encode (lawfulBitCodec_prod lawful_bytes lawful_bytes) d x
@[simp] theorem keyIndGame_decR_encode (S : Setup) (q : KeyIndQuery S) (r : KeyIndResponse) :
    (keyIndGame S).decR q (bEnc r) = r := nativeWire_decodeOut_encode lawful_keyIndResponse _ r
@[simp] theorem authGame_encQ (S : Setup) (q : AuthQuery S) : (authGame S).encQ q = bEnc q := rfl
@[simp] theorem authGame_decR_encode (S : Setup) (q : AuthQuery S) (r : AuthResponse) :
    (authGame S).decR q (bEnc r) = r := nativeWire_decodeOut_encode lawful_authResponse _ r

section ValFitsFromLen
variable {S : Sig}

mutual
@[expose] def NoNatListLay : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .base _ _ => true
  | _, .nat | _, .natFix _ | _, .list _ => false
  | _, .opt L => NoNatListLay L
  | _, .sum L M | _, .prod L M => NoNatListLay L && NoNatListLay M
  | _, .tag T => NoNatListTag T

@[expose] def NoNatListTag : {t : Ty S} → TagLay t → Bool
  | _, .one L => NoNatListLay L
  | _, .cons L T => NoNatListLay L && NoNatListTag T
end

mutual
theorem valFitsW_of_noNatList {w : Nat} (enc : EncFn S) :
    ∀ {t : Ty S} (L : Lay t), NoNatListLay L = true → ∀ (v : t.denote),
      Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .opt _, _, none, _ => trivial
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ => Bool.noConfusion h
  | _, .base _ _, _, _, hf => by simp only [layEnc] at hf; exact hf
  | _, .opt L, h, some a, hf =>
      valFitsW_of_noNatList enc L h a (fits_mono hf (by simp only [layEnc, List.length_cons]; omega))
  | _, .sum L _, h, .inl a, hf =>
      valFitsW_of_noNatList enc L (Bool.and_eq_true_iff.1 h).1 a
        (fits_mono hf (by simp only [layEnc, List.length_cons]; omega))
  | _, .sum _ M, h, .inr b, hf =>
      valFitsW_of_noNatList enc M (Bool.and_eq_true_iff.1 h).2 b
        (fits_mono hf (by simp only [layEnc, List.length_cons]; omega))
  | _, .prod L M, h, v, hf => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; simp only [layEnc, List.length_append] at hf
      exact ⟨valFitsW_of_noNatList enc L h1 v.1 (fits_mono hf (by omega)),
        valFitsW_of_noNatList enc M h2 v.2 (fits_mono hf (by omega))⟩
  | _, .tag T, h, v, hf => by
      simp only [layEnc, List.length_append] at hf
      exact valFitsW_of_noNatListTag enc T h v (fits_mono hf (by omega))

theorem valFitsW_of_noNatListTag {w : Nat} (enc : EncFn S) :
    ∀ {t : Ty S} (T : TagLay t), NoNatListTag T = true → ∀ (v : t.denote),
      Fits w (tagPay enc T v).length → ValFitsW w enc t v
  | _, .one L, h, v, hf => by simp only [tagPay] at hf; exact valFitsW_of_noNatList enc L h v hf
  | _, .cons L _, h, .inl a, hf => by
      simp only [tagPay] at hf; exact valFitsW_of_noNatList enc L (Bool.and_eq_true_iff.1 h).1 a hf
  | _, .cons _ T, h, .inr b, hf => by
      simp only [tagPay] at hf; exact valFitsW_of_noNatListTag enc T (Bool.and_eq_true_iff.1 h).2 b hf
end
end ValFitsFromLen

/-! ## 2. Declarative `WireSchema`s, `CodecBundle`s, and Native `Lay`s -/

@[expose] def unitSchema : WireSchema pqAtomicSig .unit := .unit
@[expose] def boolSchema : WireSchema pqAtomicSig .bool := .bool
@[expose] def pbPqSchema (k : ℕ+) : WireSchema pqAtomicSig (PB k) :=
  WireSchema.bytes (S := pqAtomicSig) (.pbytes k)
@[expose] def pbPairSchema (a b : ℕ+) : WireSchema pqAtomicSig (.prod (PB a) (PB b)) :=
  .prod (pbPqSchema a) (pbPqSchema b)
@[expose] def pbTripleSchema (a b c : ℕ+) :
    WireSchema pqAtomicSig (.prod (PB a) (.prod (PB b) (PB c))) :=
  .prod (pbPqSchema a) (pbPairSchema b c)
@[expose] def optPbSchema (k : ℕ+) : WireSchema pqAtomicSig (.opt (PB k)) := .opt (pbPqSchema k)
@[expose] def fin2PairSchema {t : Ty pqAtomicSig} (s : WireSchema pqAtomicSig t) :
    WireSchema pqAtomicSig (.prod .bool t) := .prod boolSchema s
@[expose] def pu32Schema : WireSchema pqAtomicSig PU32 :=
  WireSchema.blob (S := pqAtomicSig) .pu32 (.fixed 32)
@[expose] def finSchema (m : Nat) : WireSchema pqAtomicSig (FinT m) :=
  WireSchema.blob (S := pqAtomicSig) (.fin m) (.seq (.listFixed 1) (.fixed 1))

local notation "pS" => pbPqSchema
local notation "fS" => finSchema
local notation "uS" => pu32Schema

@[expose] def bundleSchema : WireSchema pqAtomicSig BT :=
  .prod (pS 32) (.prod uS (.prod (pS 32) (.prod (pS 64)
    (.prod (.opt (.prod uS (pS 32))) (.prod uS (.prod (pS 1568) (pS 64)))))))
@[expose] def hdrSchema : WireSchema pqAtomicSig HT :=
  .prod (pS 32) (.prod (pS 32) (.prod uS (.prod (.opt uS) (.prod uS (pS 1568)))))
@[expose] def preKeyMsgSchema : WireSchema pqAtomicSig preKeyMsgT :=
  .prod hdrSchema (.prod (pS 32) (.prod (pS authMaxWireLen) (pS authMaxWireLen)))
@[expose] def sidSchema (S : Setup) : WireSchema pqAtomicSig (sidT (ℓ := 0) (Pt := Empty) S) :=
  .tagged (.cons (.prod (fS S.N_id) (fS S.N_send_opk)) (.cons (.prod (fS S.N_id) (fS S.N_send_no_opk))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_recv) (fS S.N_opk)))
      (.one (.prod (fS S.N_id) (.prod (fS S.N_recv) (fS S.N_no_opk)))))))
@[expose] def keyIndQSchema (S : Setup) : WireSchema pqAtomicSig (KQT S) :=
  .tagged (.cons (fS S.N_id) (.cons (fS S.N_id) (.cons (.prod (fS S.N_id) (fS S.N_recv))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_recv) (fS S.N_opk)))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_send_opk) bundleSchema))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_send_no_opk) bundleSchema))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_recv) (.prod (fS S.N_opk) hdrSchema)))
    (.cons (.prod (fS S.N_id) (.prod (fS S.N_recv) (.prod (fS S.N_no_opk) hdrSchema)))
    (.cons (sidSchema S) (.cons (pS 192) (.cons unitSchema (.cons (sidSchema S)
    (.cons (pS 32) (.one (.prod (fS S.N_id) (fS S.N_recv))))))))))))))))
@[expose] def authQSchema : WireSchema pqAtomicSig authQT :=
  .tagged (.cons .nat (.cons .nat (.cons (.prod .nat .nat) (.cons (.prod .nat (.prod .nat .nat))
    (.cons (.prod .nat (.prod .nat (.prod bundleSchema (.prod (pS authMaxMsgLen) (pS authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod bundleSchema (.prod (pS authMaxMsgLen) (pS authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgSchema)))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgSchema)))
    (.cons (pS 192) (.cons (.prod (pS 32) (pS 32)) (.cons unitSchema (.one (pS 32)))))))))))))

@[expose] def unitLay : Lay (S := pqAtomicSig) .unit := .unit
@[expose] def boolLay : Lay (S := pqAtomicSig) .bool := .bool
@[expose] def pbPqLay (k : ℕ+) : Lay (S := pqAtomicSig) (PB k) := pbLay k
@[expose] def pbPairLay (a b : ℕ+) : Lay (S := pqAtomicSig) (.prod (PB a) (PB b)) := .prod (pbPqLay a) (pbPqLay b)
@[expose] def optPbLay (k : ℕ+) : Lay (S := pqAtomicSig) (.opt (PB k)) := .opt (pbPqLay k)
@[expose] def fin2PairLay {t : Ty pqAtomicSig} (L : Lay t) : Lay (.prod .bool t) := .prod boolLay L

local notation "pL" => pbPqLay
local notation "fL" => finLay
local notation "uL" => pu32Lay

@[expose] def bundleLay : Lay (S := pqAtomicSig) BT :=
  .prod (pL 32) (.prod uL (.prod (pL 32) (.prod (pL 64)
    (.prod (.opt (.prod uL (pL 32))) (.prod uL (.prod (pL 1568) (pL 64)))))))
@[expose] def hdrLay : Lay (S := pqAtomicSig) HT :=
  .prod (pL 32) (.prod (pL 32) (.prod uL (.prod (.opt uL) (.prod uL (pL 1568)))))
@[expose] def preKeyMsgLay : Lay (S := pqAtomicSig) preKeyMsgT :=
  .prod hdrLay (.prod (pL 32) (.prod (pL authMaxWireLen) (pL authMaxWireLen)))
@[expose] def sidLay (S : Setup) : Lay (S := pqAtomicSig) (sidT (ℓ := 0) (Pt := Empty) S) :=
  .tag (.cons (.prod (fL S.N_id) (fL S.N_send_opk)) (.cons (.prod (fL S.N_id) (fL S.N_send_no_opk))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_recv) (fL S.N_opk)))
      (.one (.prod (fL S.N_id) (.prod (fL S.N_recv) (fL S.N_no_opk)))))))
@[expose] def keyIndQLay (S : Setup) : Lay (S := pqAtomicSig) (KQT S) :=
  .tag (.cons (fL S.N_id) (.cons (fL S.N_id) (.cons (.prod (fL S.N_id) (fL S.N_recv))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_recv) (fL S.N_opk)))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_send_opk) bundleLay))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_send_no_opk) bundleLay))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_recv) (.prod (fL S.N_opk) hdrLay)))
    (.cons (.prod (fL S.N_id) (.prod (fL S.N_recv) (.prod (fL S.N_no_opk) hdrLay)))
    (.cons (sidLay S) (.cons (pL 192) (.cons unitLay (.cons (sidLay S)
    (.cons (pL 32) (.one (.prod (fL S.N_id) (fL S.N_recv))))))))))))))))
@[expose] def authQLay : Lay (S := pqAtomicSig) authQT :=
  .tag (.cons .nat (.cons .nat (.cons (.prod .nat .nat) (.cons (.prod .nat (.prod .nat .nat))
    (.cons (.prod .nat (.prod .nat (.prod bundleLay (.prod (pL authMaxMsgLen) (pL authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod bundleLay (.prod (pL authMaxMsgLen) (pL authMaxMsgLen)))))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgLay)))
    (.cons (.prod .nat (.prod .nat (.prod .nat preKeyMsgLay)))
    (.cons (pL 192) (.cons (.prod (pL 32) (pL 32)) (.cons unitLay (.one (pL 32)))))))))))))

@[simp] theorem keyIndQSchema_toLay (S : Setup) : (keyIndQSchema S).toLay = keyIndQLay S := by
  simp only [keyIndQSchema, sidSchema, bundleSchema, hdrSchema, pbPqSchema, finSchema, pu32Schema,
    unitSchema, WireSchema.toLay, TagSchema.toLay, keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay,
    pbLay, finLay, DesSlope.finLayGen, pu32Lay, DesSlope.pu32LayGen, unitLay]
@[simp] theorem authQSchema_toLay : authQSchema.toLay = authQLay := by
  simp only [authQSchema, bundleSchema, preKeyMsgSchema, hdrSchema, pbPqSchema, pu32Schema,
    unitSchema, WireSchema.toLay, TagSchema.toLay, authQLay, bundleLay, preKeyMsgLay, hdrLay,
    pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen, unitLay]

theorem unitBundle {w : Nat} (hw : 0 < w) : CodecBundle pqBaseCodec w unitSchema := ⟨hw, trivial⟩
theorem boolBundle {w : Nat} (hw : 0 < w) : CodecBundle pqBaseCodec w boolSchema := ⟨hw, trivial⟩
theorem pbPqBundle {w : Nat} (hw : 0 < w) (k : ℕ+) : CodecBundle pqBaseCodec w (pbPqSchema k) := ⟨hw, trivial⟩
theorem pbPairBundle {w : Nat} (hw : 0 < w) (a b : ℕ+) : CodecBundle pqBaseCodec w (pbPairSchema a b) := ⟨hw, trivial, trivial⟩
theorem pbTripleBundle {w : Nat} (hw : 0 < w) (a b c : ℕ+) : CodecBundle pqBaseCodec w (pbTripleSchema a b c) :=
  ⟨hw, trivial, trivial, trivial⟩
theorem optPbBundle {w : Nat} (hw : 0 < w) (k : ℕ+) : CodecBundle pqBaseCodec w (optPbSchema k) := ⟨hw, trivial⟩
theorem fin2PairBundle {w : Nat} {t : Ty pqAtomicSig} {s : WireSchema pqAtomicSig t}
    (B : CodecBundle pqBaseCodec w s) : CodecBundle pqBaseCodec w (fin2PairSchema s) := ⟨B.hw, trivial, B.hW⟩

@[simp] theorem unit_layEnc (u : Unit) : layEnc pqEnc unitLay u = bEnc u := by simp only [unitLay, layEnc]; rfl
theorem unit_layOK (u : Unit) : LayOK pqEnc unitLay u := by simp only [unitLay, LayOK]
@[simp] theorem bool_layEnc (b : Bool) : layEnc pqEnc boolLay b = bEnc b := by cases b <;> (simp only [boolLay, layEnc]; rfl)
theorem bool_layOK (b : Bool) : LayOK pqEnc boolLay b := by simp only [boolLay, LayOK]
@[simp] theorem pbPq_layEnc (k : ℕ+) (x : Bytes) : layEnc pqEnc (pL k) x = bEnc x := by simp only [pbPqLay, pbLay, layEnc]; rfl
theorem pbPq_layOK (k : ℕ+) (x : Bytes) : LayOK pqEnc (pL k) x := by
  unfold pbPqLay; rw [PqAnsBridge.sEnc_eq_aEnc]; exact pb_layOK (ℓ := 0) (Pt := Empty) k x
@[simp] theorem pbPair_layEnc (a b : ℕ+) (x : Bytes × Bytes) : layEnc pqEnc (pbPairLay a b) x = bEnc x := by
  simp only [pbPairLay, layEnc, pbPq_layEnc]; rfl
theorem pbPair_layOK (a b : ℕ+) (x : Bytes × Bytes) : LayOK pqEnc (pbPairLay a b) x := by
  simp only [pbPairLay, LayOK]; exact ⟨pbPq_layOK a x.1, pbPq_layOK b x.2⟩
@[simp] theorem optPb_layEnc (k : ℕ+) (x : Option Bytes) : layEnc pqEnc (optPbLay k) x = bEnc x :=
  PqLay.layEnc_opt_codec pqEnc (pL k) inferInstance (pbPq_layEnc k) x
theorem optPb_layOK (k : ℕ+) (x : Option Bytes) : LayOK pqEnc (optPbLay k) x :=
  layOK_opt_all pqEnc (pL k) (pbPq_layOK k) x
@[simp] theorem fin2Pair_layEnc {t : Ty pqAtomicSig} (L : Lay t) (b : Bool) (y : t.denote) :
    layEnc pqEnc (fin2PairLay L) (b, y) = bEnc b ++ layEnc pqEnc L y := by
  simp only [fin2PairLay, layEnc, bool_layEnc]
theorem fin2Pair_layOK {t : Ty pqAtomicSig} (L : Lay t) {b : Bool} {y : t.denote} (hy : LayOK pqEnc L y) :
    LayOK pqEnc (fin2PairLay L) (b, y) := by simp only [fin2PairLay, LayOK]; exact ⟨bool_layOK b, hy⟩

private theorem bundle_layOK (v : (BT).denote) : LayOK pqEnc bundleLay v := by
  simp only [bundleLay, LayOK]
  exact ⟨pbPq_layOK 32 _, pu32_layOK _, pbPq_layOK 32 _, pbPq_layOK 64 _,
    layOK_opt_all _ (.prod uL (pL 32)) (fun p => by simp only [LayOK]; exact ⟨pu32_layOK p.1, pbPq_layOK 32 p.2⟩) _,
    pu32_layOK _, pbPq_layOK 1568 _, pbPq_layOK 64 _⟩

private theorem bundle_layEnc (b : PreKeyBundleInput) :
    layEnc pqEnc bundleLay (bundleV (ℓ := 0) (Pt := Empty) b) = bEnc b := by
  rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩; delta instBitCodecPreKeyBundleInput
  simp only [bundleLay, bundleV, layEnc, pbPq_layEnc, pu32_layEnc, List.append_assoc]
  rw [PqLay.layEnc_opt_codec pqEnc (.prod uL (pL 32)) inferInstance (fun _ => by simp only [layEnc, pu32_layEnc, pbPq_layEnc]; rfl) opkB?]

private theorem hdr_layOK (v : (HT).denote) : LayOK pqEnc hdrLay v := by
  simp only [hdrLay, LayOK]
  exact ⟨pbPq_layOK 32 _, pbPq_layOK 32 _, pu32_layOK _, layOK_opt_all _ uL pu32_layOK _, pu32_layOK _, pbPq_layOK 1568 _⟩

private theorem hdr_layEnc (h : HandshakeHdr) : layEnc pqEnc hdrLay (hdrV (ℓ := 0) (Pt := Empty) h) = bEnc h := by
  rcases h with ⟨_, _, _, opkId?, _, _⟩; delta instBitCodecHandshakeHdr
  simp only [hdrLay, hdrV, layEnc, pbPq_layEnc, pu32_layEnc, List.append_assoc]
  rw [PqLay.layEnc_opt_codec pqEnc uL inferInstance pu32_layEnc opkId?]

private theorem preKeyMsg_layOK (v : preKeyMsgT.denote) : LayOK pqEnc preKeyMsgLay v := by
  simp only [preKeyMsgLay, LayOK]
  exact ⟨hdr_layOK v.1, pbPq_layOK 32 v.2.1, pbPq_layOK authMaxWireLen v.2.2.1, pbPq_layOK authMaxWireLen v.2.2.2⟩

private theorem preKeyMsg_layEnc (m : PreKeyMsg) : layEnc pqEnc preKeyMsgLay (preKeyMsgV m) = bEnc m := by
  rcases m with ⟨_, _, _, _⟩; delta instBitCodecPreKeyMsg
  simp only [preKeyMsgLay, preKeyMsgV, layEnc, hdr_layEnc, pbPq_layEnc, List.append_assoc]

private theorem layOK_mk_tag {S : Sig} {enc : EncFn S} {t : Ty S} {T : TagLay t} {v : t.denote}
    (h : TagOK enc T v) : LayOK enc (.tag T) v := by simp only [LayOK]; exact h
private theorem tagOK_mk_one {S : Sig} {enc : EncFn S} {t : Ty S} {L : Lay t} {v : t.denote}
    (h : LayOK enc L v) : TagOK enc (.one L) v := by simp only [TagOK]; exact h
private theorem tagOK_mk_inl {S : Sig} {enc : EncFn S} {t u : Ty S} {L : Lay t} {T : TagLay u}
    {a : t.denote} (h : LayOK enc L a) : TagOK enc (.cons L T) (.inl a) := by simp only [TagOK]; exact h
private theorem tagOK_mk_inr {S : Sig} {enc : EncFn S} {t u : Ty S} {L : Lay t} {T : TagLay u}
    {b : u.denote} (h : TagOK enc T b) : TagOK enc (.cons L T) (.inr b) := by simp only [TagOK]; exact h

private theorem sid_layOK (S : Setup) (v : (sidT (ℓ := 0) (Pt := Empty) S).denote) : LayOK pqEnc (sidLay S) v := by
  unfold sidLay; apply layOK_mk_tag
  rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    { repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp only [LayOK]; first | exact ⟨fin_layOK _ _, fin_layOK _ _⟩ | exact ⟨fin_layOK _ _, fin_layOK _ _, fin_layOK _ _⟩ }

private theorem encode_unit_eq : bEnc () = [] := rfl

private theorem sid_layEnc (S : Setup) (sid : SessionId S) :
    layEnc pqEnc (sidLay S) (sidV (ℓ := 0) (Pt := Empty) sid) = bEnc sid := by
  cases sid <;>
    { delta instBitCodecSessionId; dsimp only [sidLay, sidV]; rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, fin_layEnc, List.append_assoc]; try rfl }

theorem keyIndQ_layOK (S : Setup) (q : KeyIndQuery S) : LayOK pqEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc q) := by
  unfold keyIndQLay; apply layOK_mk_tag
  cases q <;>
    { dsimp only [pqKeyIndCodec, keyIndCodec, keyIndQenc]
      repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp only [LayOK, fin_layOK, bundle_layOK, hdr_layOK, sid_layOK, pbPq_layOK, unit_layOK, and_self] }

theorem keyIndQ_layEnc (S : Setup) (q : KeyIndQuery S) :
    bEnc q = layEnc pqEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc q) := by
  cases q <;>
    { delta instBitCodecKeyIndQuery; dsimp only [pqKeyIndCodec, keyIndCodec, keyIndQenc, keyIndQLay]
      rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, fin_layEnc, bundle_layEnc, hdr_layEnc, sid_layEnc, pbPq_layEnc,
        unit_layEnc, encode_unit_eq, List.append_nil, List.append_assoc]; try rfl }

private theorem keyIndQLay_unfold (S : Setup) :
    NoListLay (keyIndQLay S) = true ∧ NoNatListLay (keyIndQLay S) = true ∧ layWB (keyIndQLay S) ≤ 15 ∧
    laySlope (keyIndQLay S) = 65 ∧ layConst (keyIndQLay S) ≤ 25000 ∧ layMaxK (keyIndQLay S) = 32 ∧
    layPhaseDesLen (keyIndQLay S) ≤ 7100 := by
  dsimp only [keyIndQLay, sidLay, bundleLay, hdrLay, pbPqLay, pbLay, finLay, DesSlope.finLayGen,
    pu32Lay, DesSlope.pu32LayGen, unitLay]
  refine ⟨by simp only [NoListLay, NoListTag]; decide, by simp only [NoNatListLay, NoNatListTag]; decide,
    by simp only [layWB, DesCost.tagWB, DesTag.TagLay.depth]; decide,
    by simp only [laySlope, DesSlope.tagSlope]; decide,
    by simp only [layConst, DesSlope.tagConst, LeafSpec.Frame.size]; decide,
    by simp only [layMaxK, DesSlope.tagMaxK, DesSlope.frameMaxK]; decide,
    by simp only [layPhaseDesLen, DesSlope.layDesLenN, DesSlope.tagDesLenN, Code.cpFrameLen]; decide⟩

theorem keyIndQLay_noList (S : Setup) : NoListLay (keyIndQLay S) = true := (keyIndQLay_unfold S).1
theorem keyIndQLay_noNatList (S : Setup) : NoNatListLay (keyIndQLay S) = true := (keyIndQLay_unfold S).2.1
theorem keyIndQLay_layWB_le (S : Setup) : layWB (keyIndQLay S) ≤ 15 := (keyIndQLay_unfold S).2.2.1
theorem keyIndQLay_laySlope (S : Setup) : laySlope (keyIndQLay S) = 65 := (keyIndQLay_unfold S).2.2.2.1
theorem keyIndQLay_layConst_le (S : Setup) : layConst (keyIndQLay S) ≤ 25000 := (keyIndQLay_unfold S).2.2.2.2.1
theorem keyIndQLay_layMaxK (S : Setup) : layMaxK (keyIndQLay S) = 32 := (keyIndQLay_unfold S).2.2.2.2.2.1
theorem keyIndQLay_phaseDesLen_le (S : Setup) : layPhaseDesLen (keyIndQLay S) ≤ 7100 := (keyIndQLay_unfold S).2.2.2.2.2.2

theorem keyIndQBundle (S : Setup) {w : Nat} (hw : 64 ≤ w) : CodecBundle pqBaseCodec w (keyIndQSchema S) :=
  CodecBundle.ofWordBits (by omega) (by rw [WireSchema.wordBits, keyIndQSchema_toLay]; exact le_trans (keyIndQLay_layWB_le S) (by omega))

theorem keyIndQ_valFitsW_of_fits {S : Setup} {w : Nat} (q : KeyIndQuery S) (hf : Fits w (bEnc q).length) :
    ValFitsW w pqEnc (KQT S) ((pqKeyIndCodec S).qenc q) := by
  rw [keyIndQ_layEnc S q] at hf; exact valFitsW_of_noNatList _ (keyIndQLay S) (keyIndQLay_noNatList S) _ hf

theorem authQ_layOK (S : Setup) (q : AuthQuery S) : LayOK pqEnc authQLay ((authCodec S).qenc q) := by
  unfold authQLay; apply layOK_mk_tag
  cases q <;>
    { dsimp only [authCodec, authQenc]
      repeat first | apply tagOK_mk_inr | apply tagOK_mk_inl | apply tagOK_mk_one
      simp only [LayOK, bundle_layOK, preKeyMsg_layOK, pbPq_layOK, unit_layOK, and_self] }

theorem authQ_layEnc (S : Setup) (q : AuthQuery S) :
    bEnc q = layEnc pqEnc authQLay ((authCodec S).qenc q) := by
  cases q <;>
    { delta instBitCodecAuthQuery; dsimp only [authCodec, authQenc, authQLay]; rw [DesTag.layEnc_tag]
      repeat first | rw [DesTag.tagPay_inr] | rw [DesTag.tagPay_inl] | rw [DesTag.tagPay_one]
      simp only [TagLay.idx, layEnc, bundle_layEnc, preKeyMsg_layEnc, pbPq_layEnc, unit_layEnc,
        encode_unit_eq, List.append_nil, List.append_assoc]; try rfl }

private theorem authQLay_unfold :
    NoListLay authQLay = true ∧ layWB authQLay ≤ 13 ∧ laySlope authQLay = 65 ∧
    layConst authQLay ≤ 25000 ∧ layMaxK authQLay = 32 ∧ layPhaseDesLen authQLay ≤ 5000 := by
  dsimp only [authQLay, bundleLay, preKeyMsgLay, hdrLay, pbPqLay, pbLay, pu32Lay, DesSlope.pu32LayGen, unitLay]
  refine ⟨by simp only [NoListLay, NoListTag]; decide,
    by simp only [layWB, DesCost.tagWB, DesTag.TagLay.depth]; decide,
    by simp only [laySlope, DesSlope.tagSlope]; decide,
    by simp only [layConst, DesSlope.tagConst, LeafSpec.Frame.size]; decide,
    by simp only [layMaxK, DesSlope.tagMaxK, DesSlope.frameMaxK]; decide,
    by simp only [layPhaseDesLen, DesSlope.layDesLenN, DesSlope.tagDesLenN, Code.cpFrameLen]; decide⟩

theorem authQLay_noList : NoListLay authQLay = true := authQLay_unfold.1
theorem authQLay_layWB_le : layWB authQLay ≤ 13 := authQLay_unfold.2.1
theorem authQLay_laySlope : laySlope authQLay = 65 := authQLay_unfold.2.2.1
theorem authQLay_layConst_le : layConst authQLay ≤ 25000 := authQLay_unfold.2.2.2.1
theorem authQLay_layMaxK : layMaxK authQLay = 32 := authQLay_unfold.2.2.2.2.1
theorem authQLay_phaseDesLen_le : layPhaseDesLen authQLay ≤ 5000 := authQLay_unfold.2.2.2.2.2

theorem authQBundle {w : Nat} (hw : 64 ≤ w) : CodecBundle pqBaseCodec w authQSchema :=
  CodecBundle.ofWordBits (by omega) (by rw [WireSchema.wordBits, authQSchema_toLay]; exact le_trans authQLay_layWB_le (by omega))

private theorem bundleLay_noNatList : NoNatListLay bundleLay = true := rfl
private theorem preKeyMsgLay_noNatList : NoNatListLay preKeyMsgLay = true := rfl
private theorem fin_fits_of_le32 {N w : Nat} (hN : N ≤ 2 ^ 32) (hw : 64 ≤ w) (u : Fin N) : Fits w u.val := by
  have : 2 ^ 32 < 2 ^ 64 := by decide
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; have := u.isLt; unfold Fits; omega
private theorem fits_sEnc_pb {w : Nat} {m : ℕ+} {bs : Bytes} (h : Fits w (bEnc bs).length) : ValFitsW w pqEnc (PB m) bs := h

theorem authQ_valFitsW_of_fits {S : Setup} {w : Nat} (hS : SetupFits32 S) (hw : 64 ≤ w)
    (q : AuthQuery S) (hf : Fits w (bEnc q).length) : ValFitsW w pqEnc authQT ((authCodec S).qenc q) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS; rw [authQ_layEnc S q] at hf
  have hUnw : ∀ {t : Ty pqAtomicSig} (L : Lay t) (v : t.denote), Fits w (layEnc pqEnc L v).length →
      NoNatListLay L = true → ValFitsW w pqEnc t v := fun L v h hn => valFitsW_of_noNatList _ L hn v h
  cases q with
  | initPrin u | corruptIK u => exact fin_fits_of_le32 hId hw u
  | genSPK u j => exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hRecv hw j⟩
  | genOPK u j o => exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hOpk hw o⟩
  | sendOPK u i b _ _ | sendNoOPK u i b _ _ =>
      dsimp only [authCodec, authQenc, authQLay] at hf ⊢; rw [DesTag.layEnc_tag] at hf
      repeat first | rw [DesTag.tagPay_inr] at hf | rw [DesTag.tagPay_inl] at hf
      simp only [layEnc, pbPq_layEnc, List.length_append] at hf
      first
      | exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hSendOpk hw i, hUnw bundleLay (bundleV b) (fits_mono hf (by omega)) bundleLay_noNatList, fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
      | exact ⟨fin_fits_of_le32 hId hw u, fin_fits_of_le32 hSendNoOpk hw i, hUnw bundleLay (bundleV b) (fits_mono hf (by omega)) bundleLay_noNatList, fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
  | recvOPK k j o msg | recvNoOPK k j o msg =>
      dsimp only [authCodec, authQenc, authQLay] at hf ⊢; rw [DesTag.layEnc_tag] at hf
      repeat first | rw [DesTag.tagPay_inr] at hf | rw [DesTag.tagPay_inl] at hf
      simp only [layEnc, List.length_append] at hf
      first
      | exact ⟨fin_fits_of_le32 hId hw k, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hOpk hw o, hUnw preKeyMsgLay (preKeyMsgV msg) (fits_mono hf (by omega)) preKeyMsgLay_noNatList⟩
      | exact ⟨fin_fits_of_le32 hId hw k, fin_fits_of_le32 hRecv hw j, fin_fits_of_le32 hNoOpk hw o, hUnw preKeyMsgLay (preKeyMsgV msg) (fits_mono hf (by omega)) preKeyMsgLay_noNatList⟩
  | roQuery _ | registerKey _ =>
      dsimp only [authCodec, authQenc, authQLay] at hf ⊢; rw [DesTag.layEnc_tag] at hf
      repeat first | rw [DesTag.tagPay_inr] at hf | rw [DesTag.tagPay_inl] at hf | rw [DesTag.tagPay_one] at hf
      simp only [pbPq_layEnc, List.length_append] at hf
      exact fits_sEnc_pb (fits_mono hf (by omega))
  | roRootQuery _ _ =>
      dsimp only [authCodec, authQenc, authQLay] at hf ⊢; rw [DesTag.layEnc_tag] at hf
      repeat first | rw [DesTag.tagPay_inr] at hf | rw [DesTag.tagPay_inl] at hf
      simp only [layEnc, pbPq_layEnc, List.length_append] at hf
      exact ⟨fits_sEnc_pb (fits_mono hf (by dsimp only; omega)), fits_sEnc_pb (fits_mono hf (by dsimp only; omega))⟩
  | revealDhSecrets => trivial

/-! ## 3. Serializer Combinators (`nserConst`, `nserBranch`, `flatSerLenB`) -/

section SerCombinators
theorem regLen_ge13 : 13 ≤ regLen.val := by decide

theorem flatSer_time_bits_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        48 * ((flatSer (w := w) h13 t h π).bits v).length + tyNodes t * (2 * (π.length + tyNodes t) + 42)
  | .unit, _, _, _ => Nat.zero_le _
  | .bool, _, π, _ | .nat, _, π, _ | .base _, _, π, _ | .opt _, _, π, none => by
      have := navCode_length_le π; simp only [flatSer, nserBool, nserNat, nserBase, nserOpt, tyNodes, List.length_singleton]; nlinarith
  | .opt t, h, π, some a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 t h (π ++ [false]) a
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, π, v => by
      have ih1 := flatSer_time_bits_le (w := w) h13 t h.1 (π ++ [false]) v.1
      have ih2 := flatSer_time_bits_le (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserProd, List.length_append, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π, .inl a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 t h.1 (π ++ [true]) a
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π, .inr b => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_le (w := w) h13 u h.2 (π ++ [true]) b
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _, _ | .tbl _, h, _, _ => h.elim

@[expose] def NoNatTbl {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool => True | .nat | .list _ | .tbl _ => False
  | .opt t => NoNatTbl t | .prod t u | .sum t u => NoNatTbl t ∧ NoNatTbl u

private theorem toQueryNoNatTbl {S : Sig} : ∀ {t : Ty S}, NoNatTbl t → Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl t
  | .base _, _ | .unit, _ | .bool, _ => trivial | .nat, h | .list _, h | .tbl _, h => h.elim
  | .opt t, h => toQueryNoNatTbl (t := t) h | .prod t u, h | .sum t u, h => ⟨toQueryNoNatTbl (t := t) h.1, toQueryNoNatTbl (t := u) h.2⟩

theorem flatSer_time_bits_noNat_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (h : tyFlat t) (hn : NoNatTbl t) (π : List Bool) (v : t.denote) :
    (flatSer (w := w) h13 t h π).time v ≤
      24 * ((flatSer (w := w) h13 t h π).bits v).length + tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have := PqQuerySer.flatSer_time_bits_noNat_le' (w := w) h13 t h (toQueryNoNatTbl hn) π v
  have := Nat.mul_le_mul_left (tyNodes t) (show 2 * (π.length + tyNodes t) + 20 ≤ 2 * (π.length + tyNodes t) + 42 by omega); omega

section NSerComb
variable {S : Sig} {w : Nat} {enc : EncFn S} {lenR : Fin numRegs}

@[expose] def nserConst (h13 : 13 ≤ lenR.val) (t : Ty S) (bs π : List Bool) : NSerI w enc lenR t π where
  code o := wrConstSeq lenR bs o
  len := 12 * bs.length
  code_length o := wrConstSeq_length lenR bs o
  qfree o := qfree_wrConstSeq lenR bs o
  bits _ := bs
  time _ := 16 * bs.length
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o _ _ _ _ acc hc :=
    let ⟨g, hg⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 bs acc o hc
    ⟨g, hg.mono' (fun _ h => h.wrPre) (fun _ _ _ hq => hq) le_rfl⟩

theorem sp_nserConst {N : Nat} (h13 : 13 ≤ lenR.val) (t : Ty S) (bs π : List Bool) (o : Nat)
    (ho : o + (nserConst (w := w) (enc := enc) h13 t bs π).len ≤ N) :
    SmallP N ((nserConst (w := w) (enc := enc) h13 t bs π).code o) := sp_wrConstSeq lenR bs o ho

theorem sp_nserPrefixed {N : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : NSerI w enc lenR t π) (o : Nat) (ho : o + (nserPrefixed h13 pre A).len ≤ N)
    (hA : SmallP N (A.code (o + 12 * pre.length))) : SmallP N ((nserPrefixed h13 pre A).code o) := by
  simp only [nserPrefixed, smallP_append] at ho ⊢; exact ⟨sp_wrConstSeq lenR pre o (by omega), hA⟩

variable {t u : Ty S}

@[expose] def nserBranchCode (π : List Bool) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (o : Nat) : RIs :=
  navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code)

@[expose] def nserBranchBits {π : List Bool} (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) : (Ty.sum t u).denote → List Bool
  | .inl a => A.bits a | .inr b => B.bits b

@[expose] def nserBranchTime (π : List Bool) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) : (Ty.sum t u).denote → Nat
  | .inl a => (navCode π).length + 3 + A.time a | .inr b => (navCode π).length + 3 + B.time b

theorem nserBranch_ok {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg) (o hb H R : Nat)
    (v : (Ty.sum t u).denote) (acc : List Bool) (hc : BlockAt p o (nserBranchCode π A B o)) :
    ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
      (NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length) g
      (WrPost w lenR acc (nserBranchBits A B v)) (nserBranchTime π A B v) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode π).length)
    (([RAMInstr.load rT rX] : RIs) ++ iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set oI := o + ((navCode π).length + 1); set oE := oI + 1; set oT := oI + (B.code oE).length + 2
  have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
  have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load rT rX] _ hL)
    (rfl : _ = 1)).mono'
    (Pre' := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c ∧
      c.data.regs rX = navFrom c.data.mem R π) (Q' := fun _ _ => True)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ q => q) le_rfl
  have finish : ∀ (gI : RCfg → RCfg) (tI : Nat),
      DetB (spec := spec) w M p oI ((B.code oE).length + 2 + (A.code oT).length)
        (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        gI (WrPost w lenR acc (nserBranchBits A B v)) tI →
      tI ≤ 2 + (nserBranchTime π A B v - ((navCode π).length + 3)) →
      ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + (B.len + 2 + A.len)))
        (NSerPre w enc lenR hb H R (.sum t u) v π acc (nserBranchBits A B v).length) g
        (WrPost w lenR acc (nserBranchBits A B v)) (nserBranchTime π A B v) := fun gI tI hI htI => by
    have hLI := det_seq hLoad hI fun c _ ⟨hc', hX⟩ _ => by
      have hreg : ∀ i ≠ rT, (execs [.load rT rX] c).data.regs i = c.data.regs i :=
        fun i hi => by simp only [execs, exec, MainSecurity.RAMData.set, Function.update_of_ne hi]
      exact ⟨⟨⟨hc'.wrPre.wpos, by rw [hreg _ (by decide)]; exact hc'.wrPre.one,
        by rw [hreg _ (by decide)]; exact hc'.wrPre.zero, by rw [hreg _ (by decide)]; exact hc'.wrPre.wr,
        by rw [hreg _ (by decide)]; exact hc'.wrPre.words, by rw [hreg _ hneL]; exact hc'.wrPre.len,
        by rw [hreg _ (by decide)]; exact hc'.wrPre.fit⟩,
        by rw [hreg _ (by decide)]; exact hc'.root, by rw [hreg _ (by decide)]; exact hc'.hpLeC,
        hc'.navIn, hc'.repr⟩, by simp only [execs, exec, MainSecurity.RAMData.set, Function.update_self, hX]⟩
    have hLI' := DetB.len_eq (len' := 1 + (B.len + 2 + A.len))
      (hLI.mono' (Q' := WrPost w lenR acc (nserBranchBits A B v))
        (t' := nserBranchTime π A B v - (navCode π).length) (fun _ h => h)
        (fun _ _ _ hq => ⟨hq.2.1, hq.2.2.1, fun i i1 i2 i3 i4 i5 i6 i7 => by
          rw [hq.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp only [execs, exec, MainSecurity.RAMData.set, Function.update_of_ne i2]⟩)
        (by cases v <;> simp only [nserBranchTime, List.length_singleton] at htI ⊢ <;> omega))
      (by simp only [A.code_length, B.code_length])
    exact ⟨_, (det_after_navSer h13 hnav hLI').mono' (fun _ h => h) (fun _ _ _ q => q)
      (by cases v <;> dsimp only [nserBranchTime] <;> omega)⟩
  cases v with
  | inl a =>
      obtain ⟨_, h2⟩ := A.ok (spec := spec) M p oT hb H R a acc hT
      have h2' := (DetB.len_eq h2 (A.code_length oT).symm).mono'
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length)
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp only [↓reduceIte]; omega),
           by rw [navFrom_append]; exact hr⟩) (fun _ _ _ q => q) le_rfl
      have hI := det_ite_true (.eq rT rZ) (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h2' (fun _ _ ⟨hc', hT0⟩ => by simp only [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero, decide_true])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm rfl hq) le_rfl) (by dsimp only [nserBranchTime]; omega)
  | inr b =>
      obtain ⟨_, h2⟩ := B.ok (spec := spec) M p oE hb H R b acc hE
      have h2' := (DetB.len_eq h2 (B.code_length oE).symm).mono'
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length)
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp only [↓reduceIte]; omega),
           by rw [navFrom_append]; exact hr⟩) (fun _ _ _ q => q) le_rfl
      have hI := det_ite_false (.eq rT rZ) (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h2' (fun _ _ ⟨hc', hT0⟩ => by simp only [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero, decide_eq_false_iff_not, Nat.one_ne_zero, not_false_eq_true])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      exact finish _ _ (hI.mono' (fun _ h => h) (fun _ _ _ hq => wrPost_data (goto_data _ _).symm (goto_data _ _) hq) le_rfl) (by dsimp only [nserBranchTime]; omega)

@[expose] def nserBranch {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) : NSerI w enc lenR (.sum t u) π :=
  NSerI.mk (nserBranchCode π A B) ((navCode π).length + (1 + (B.len + 2 + A.len)))
    (fun _ => by simp only [nserBranchCode, iteC, List.length_append, List.length_cons, A.code_length, B.code_length]; omega)
    (fun _ => (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _ (fun _ => B.qfree _) (fun _ => A.qfree _))))
    (nserBranchBits A B) (nserBranchTime π A B)
    (fun v => by cases v with
      | inl a => have := A.bits_le_time a; dsimp only [nserBranchBits, nserBranchTime]; omega
      | inr b => have := B.bits_le_time b; dsimp only [nserBranchBits, nserBranchTime]; omega)
    (fun M p o hb H R v acc hc => nserBranch_ok h13 A B M p o hb H R v acc hc)

@[simp] theorem nserBranch_len {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) : (nserBranch h13 A B).len = (navCode π).length + (1 + (B.len + 2 + A.len)) := rfl
@[simp] theorem nserBranch_bits_inl {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (a : t.denote) : (nserBranch h13 A B).bits (.inl a) = A.bits a := rfl
@[simp] theorem nserBranch_bits_inr {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (b : u.denote) : (nserBranch h13 A B).bits (.inr b) = B.bits b := rfl
@[simp] theorem nserBranch_time_inl {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (a : t.denote) : (nserBranch h13 A B).time (.inl a) = (navCode π).length + 3 + A.time a := rfl
@[simp] theorem nserBranch_time_inr {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (b : u.denote) : (nserBranch h13 A B).time (.inr b) = (navCode π).length + 3 + B.time b := rfl

theorem sp_nserBranch {N : Nat} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o)) (o : Nat) (ho : o + (nserBranch h13 A B).len ≤ N) :
    SmallP N ((nserBranch h13 A B).code o) := by
  rw [nserBranch_len] at ho; unfold nserBranch nserBranchCode; dsimp only; rw [smallP_append]
  exact ⟨sp_navCode N π, trivial, sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega) (hB _ (by omega)) (hA _ (by omega))⟩

theorem sp_nserSum {N : Nat} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o)) (o : Nat) (ho : o + (nserSum h13 A B).len ≤ N) :
    SmallP N ((nserSum h13 A B).code o) := by
  simp only [nserSum] at ho ⊢; rw [smallP_append]
  exact ⟨sp_navCode N π, trivial, sp_iteC (lE := 12 + B.len) (lT := 12 + A.len)
    (by simp only [List.length_append, Code.wrConst_length, B.code_length])
    (by simp only [List.length_append, Code.wrConst_length, A.code_length]) (by omega)
    (by rw [smallP_append]; exact ⟨PqQuerySer.sp_wrConst lenR true (by omega), hB _ (by omega)⟩)
    (by rw [smallP_append]; exact ⟨PqQuerySer.sp_wrConst lenR false (by omega), hA _ (by omega)⟩)⟩
end NSerComb
end SerCombinators

/-! ## 4. Simple & Response Serializers (`keyIndRSer`, `authRSer`, `preSumSer`) -/

section SimpleSer
@[expose] def unitSer (w : Nat) (π : List Bool := []) : NSerI w pqEnc regLen .unit π := flatSer regLen_ge13 .unit trivial π
@[expose] def boolSer (w : Nat) (π : List Bool := []) : NSerI w pqEnc regLen .bool π := flatSer regLen_ge13 .bool trivial π
@[expose] def pbSer (w : Nat) (k : ℕ+) (π : List Bool := []) : NSerI w pqEnc regLen (PB k) π := flatSer regLen_ge13 (PB k) trivial π
@[expose] def pbPairSer (w : Nat) (a b : ℕ+) (π : List Bool := []) : NSerI w pqEnc regLen (.prod (PB a) (PB b)) π :=
  flatSer regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π
@[expose] def pbTripleSer (w : Nat) (a b c : ℕ+) (π : List Bool := []) : NSerI w pqEnc regLen (.prod (PB a) (.prod (PB b) (PB c))) π :=
  flatSer regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π

@[simp] theorem unitSer_bits (w : Nat) (π : List Bool) (u : Unit) : (unitSer w π).bits u = bEnc u := rfl
@[simp] theorem boolSer_bits (w : Nat) (π : List Bool) (b : Bool) : (boolSer w π).bits b = bEnc b := rfl
@[simp] theorem pbSer_bits (w : Nat) (k : ℕ+) (π : List Bool) (x : Bytes) : (pbSer w k π).bits x = bEnc x := rfl
@[simp] theorem pbPairSer_bits (w : Nat) (a b : ℕ+) (π : List Bool) (x : Bytes × Bytes) : (pbPairSer w a b π).bits x = bEnc x := rfl
@[simp] theorem pbTripleSer_bits (w : Nat) (a b c : ℕ+) (π : List Bool) (x : Bytes × Bytes × Bytes) : (pbTripleSer w a b c π).bits x = bEnc x := rfl

theorem pbSer_time_le (w : Nat) (k : ℕ+) (x : Bytes) : (pbSer w k []).time x ≤ 24 * (bEnc x).length + 44 :=
  flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial trivial [] x
theorem pbPairSer_time_le (w : Nat) (a b : ℕ+) (x : Bytes × Bytes) : (pbPairSer w a b []).time x ≤ 24 * (bEnc x).length + 144 := by
  have h := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ [] x
  simp only [pbPairSer, flatSer, nserProd, nserBase, sEnc, tyNodes, List.length_nil] at h ⊢; omega
theorem pbTripleSer_time_le (w : Nat) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) : (pbTripleSer w a b c []).time x ≤ 24 * (bEnc x).length + 260 := by
  have h := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ [] x
  simp only [pbTripleSer, flatSer, nserProd, nserBase, sEnc, tyNodes, List.length_nil] at h ⊢; omega
end SimpleSer

section RespSer
@[expose] def NoDhSecretsKeyInd : (KRT).denote → Prop
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False | _ => True
theorem noDhSecretsKeyInd_of_avoidsDh (v : (KRT).denote) (h : AvoidsDhSecrets KRT v) : NoDhSecretsKeyInd v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | trivial | simp +decide [AvoidsDhSecrets, PB] at h

@[expose] def NoDhSecretsAuth : authRT.denote → Prop
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))))) => False | _ => True
theorem noDhSecretsAuth_of_avoidsDh (v : authRT.denote) (h : AvoidsDhSecrets authRT v) : NoDhSecretsAuth v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | trivial | simp +decide [AvoidsDhSecrets, PB] at h

@[expose] def idxFlatArm (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) {π : List Bool} : NSerI w pqEnc regLen t π :=
  nserPrefixed regLen_ge13 (bEnc idx) (flatSer regLen_ge13 t ht π)

theorem sp_idxFlatArm {w N : Nat} (idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) {π : List Bool}
    (o : Nat) (ho : o + (idxFlatArm w idx t ht (π := π)).len ≤ N) :
    SmallP N ((idxFlatArm w idx t ht (π := π)).code o) := by
  simp only [idxFlatArm, nserPrefixed] at ho
  exact sp_nserPrefixed regLen_ge13 (bEnc idx) (flatSer regLen_ge13 t ht π) o ho (sp_flatSer regLen_ge13 t ht π _ (by omega))

theorem idxFlatArm_noNat_time_le (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (hn : NoNatTbl t)
    (π : List Bool) (v : t.denote) :
    (idxFlatArm w idx t ht (π := π)).time v ≤ 24 * ((idxFlatArm w idx t ht (π := π)).bits v).length + tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 t ht hn π v
  simp only [idxFlatArm, nserPrefixed, List.length_append]; omega

theorem idxFlatArm_time_le (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool) (v : t.denote) :
    (idxFlatArm w idx t ht (π := π)).time v ≤ 48 * ((idxFlatArm w idx t ht (π := π)).bits v).length + tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have := flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13 t ht π v
  simp only [idxFlatArm, nserPrefixed, List.length_append]; omega

private theorem bundle_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat BT) (v : (BT).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 BT ht π).bits v = bEnc (bundleOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
    (delta instBitCodecPreKeyBundleInput; simp only [bundleOfV, List.append_assoc]; rfl)

private theorem hdr_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat HT) (v : (HT).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 HT ht π).bits v = bEnc (hdrOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _ | _, _, _⟩ <;>
    (delta instBitCodecHandshakeHdr; simp only [hdrOfV, List.append_assoc]; rfl)

private theorem drKey_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat DKT) (v : (DKT).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 DKT ht π).bits v = bEnc (drKeyOfV (ℓ := 0) (Pt := Empty) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _⟩; delta instBitCodecDRKey; simp only [drKeyOfV, List.append_assoc]; rfl

private theorem preKeyMsg_flat_bits (w : Nat) (π : List Bool) (ht : tyFlat preKeyMsgT) (v : preKeyMsgT.denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 preKeyMsgT ht π).bits v = bEnc (preKeyMsgOfV v) := by
  rcases v with ⟨h, eph, pq, ct⟩; have hh := hdr_flat_bits w (π ++ [false]) ht.1 h; delta instBitCodecPreKeyMsg
  change (flatSer (w := w) regLen_ge13 HT ht.1 (π ++ [false])).bits h ++ (bEnc eph ++ (bEnc pq ++ bEnc ct)) = _
  rw [hh]; simp only [preKeyMsgOfV, List.append_assoc]

theorem tyFlat_pb2 : tyFlat (S := pqAtomicSig) (.prod (PB 32) (PB 32)) := ⟨trivial, trivial⟩
theorem tyFlat_bundle : tyFlat BT := ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem tyFlat_hdr : tyFlat HT := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem tyFlat_drKey : tyFlat DKT := ⟨trivial, trivial, trivial⟩
theorem tyFlat_pkm : tyFlat preKeyMsgT := ⟨tyFlat_hdr, trivial, trivial, trivial⟩
theorem tyFlat_auth6 : tyFlat (.prod DKT (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) := ⟨tyFlat_drKey, trivial, trivial, tyFlat_pkm⟩
theorem tyFlat_auth8 : tyFlat (.prod DKT (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) := ⟨tyFlat_drKey, trivial, trivial, trivial⟩
theorem noNat_pb2 : NoNatTbl (S := pqAtomicSig) (.prod (PB 32) (PB 32)) := ⟨trivial, trivial⟩
theorem noNat_bundle : NoNatTbl BT := ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem noNat_hdr : NoNatTbl HT := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem noNat_drKey : NoNatTbl DKT := ⟨trivial, trivial, trivial⟩
private theorem noNat_pkm : NoNatTbl preKeyMsgT := ⟨noNat_hdr, trivial, trivial, trivial⟩
private theorem noNat_auth6 : NoNatTbl (.prod DKT (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) := ⟨noNat_drKey, trivial, trivial, noNat_pkm⟩
private theorem noNat_auth8 : NoNatTbl (.prod DKT (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) := ⟨noNat_drKey, trivial, trivial, trivial⟩

local notation "br" => nserBranch regLen_ge13
local notation "arm" => idxFlatArm

@[expose] def keyIndRSer (w : Nat) (π : List Bool := []) : NSerI w pqEnc regLen KRT π :=
  br (arm w 0 .unit trivial) (br (arm w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2)
    (br (arm w 2 (PB 32) trivial) (br (arm w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2)
    (br (arm w 4 BT tyFlat_bundle) (br (arm w 5 HT tyFlat_hdr)
    (br (arm w 6 (.prod DKT HT) ⟨tyFlat_drKey, tyFlat_hdr⟩) (br (arm w 7 .unit trivial)
    (br (arm w 8 DKT tyFlat_drKey) (br (nserConst regLen_ge13 (dhSecretsT (ℓ := 0) (Pt := Empty)) (bEnc (0 : Nat)) _)
      (arm w 10 (PB 32) trivial))))))))))

private theorem nserBranch_time_le_of {S : Sig} {w : Nat} {enc : EncFn S} {lenR : Fin numRegs}
    {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) {P : (Ty.sum t u).denote → Prop} {C : Nat}
    (hA : ∀ a, P (.inl a) → A.time a ≤ 24 * (A.bits a).length + (C - (2 * π.length + 4)))
    (hB : ∀ b, P (.inr b) → B.time b ≤ 24 * (B.bits b).length + (C - (2 * π.length + 4))) (hC : 2 * π.length + 4 ≤ C) :
    ∀ v, P v → (nserBranch h13 A B).time v ≤ 24 * ((nserBranch h13 A B).bits v).length + C := by
  have hn := navCode_length_le π; rintro (a | b) hv
  · have := hA a hv; dsimp only [nserBranch, nserBranchBits, nserBranchTime]; omega
  · have := hB b hv; dsimp only [nserBranch, nserBranchBits, nserBranchTime]; omega

private theorem idxFlatArm_noNat_time_le_of {w idx C : Nat} (t : Ty pqAtomicSig) (ht : tyFlat t) (hn : NoNatTbl t)
    {π : List Bool} {P : t.denote → Prop} (hC : tyNodes t * (2 * (π.length + tyNodes t) + 42) ≤ C) :
    ∀ v, P v → (arm w idx t ht (π := π)).time v ≤ 24 * ((arm w idx t ht (π := π)).bits v).length + C := fun v _ =>
  le_trans (idxFlatArm_noNat_time_le w idx t ht hn π v) (by omega)

theorem keyIndRSer_bits (w : Nat) (π : List Bool) {S : Setup} (q : KeyIndQuery S)
    {v : (KRT).denote} (hv : NoDhSecretsKeyInd v) : (keyIndRSer w π).bits v = bEnc ((pqKeyIndCodec S).rdec q v) := by
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨dk, hdr⟩ | ⟨⟩ | _ | _ | _
  all_goals first
    | exact hv.elim | rfl
    | (delta instBitCodecKeyIndResponse; dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed, flatSer, nserUnit, nserProd, nserBase, sEnc]
       first | (simp only [List.append_nil]; done) | (simp only [List.append_assoc]; done))
    | (delta instBitCodecKeyIndResponse; dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]
       first | (rw [bundle_flat_bits]; done) | (rw [hdr_flat_bits]; done) | (rw [drKey_flat_bits]; done))
    | skip
  delta instBitCodecKeyIndResponse; dsimp only [pqKeyIndCodec, keyIndRdec, keyIndRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed, flatSer, nserProd]
  change bEnc (6 : Nat) ++ ((flatSer regLen_ge13 DKT tyFlat_drKey _).bits dk ++ (flatSer regLen_ge13 HT tyFlat_hdr _).bits hdr) = _
  rw [drKey_flat_bits, hdr_flat_bits, List.append_assoc]

theorem keyIndRSer_time_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup} (q : KeyIndQuery S)
    {v : (KRT).denote} (hv : NoDhSecretsKeyInd v) :
    (keyIndRSer w π).time v ≤ 24 * (bEnc ((pqKeyIndCodec S).rdec q v)).length + 4000 := by
  rw [← keyIndRSer_bits w π q hv]; revert v hv; unfold keyIndRSer
  repeat' (apply nserBranch_time_le_of regLen_ge13 _ _ ?_ ?_ (by (try simp only [List.length_append, List.length_singleton]); omega))
  all_goals first
    | (intro _ h; exact h.elim)
    | (apply idxFlatArm_noNat_time_le_of _ _ (by first | exact trivial | exact noNat_pb2 | exact noNat_bundle | exact noNat_hdr | exact noNat_drKey | exact ⟨noNat_drKey, noNat_hdr⟩)
       (try dsimp only [bundleT, hdrT, drKeyT]); simp only [tyNodes, List.length_append, List.length_singleton]; omega)

theorem sp_keyIndRSer {w N : Nat} (π : List Bool) (o : Nat) (ho : o + (keyIndRSer w π).len ≤ N) :
    SmallP N ((keyIndRSer w π).code o) := by
  revert o ho; unfold keyIndRSer
  repeat (first | refine sp_nserBranch regLen_ge13 _ _ (sp_idxFlatArm _ _ _) ?_ | refine sp_nserBranch regLen_ge13 _ _ (sp_nserConst regLen_ge13 _ _ _) ?_ | exact sp_idxFlatArm _ _ _)

@[expose] def authRSer (w : Nat) (π : List Bool := []) : NSerI w pqEnc regLen authRT π :=
  br (arm w 0 .unit trivial) (br (arm w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2)
    (br (arm w 2 (PB 32) trivial) (br (arm w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2)
    (br (arm w 4 BT tyFlat_bundle) (br (arm w 5 preKeyMsgT tyFlat_pkm)
    (br (arm w 6 (.prod DKT (.prod (PB 32) (.prod (PB 32) preKeyMsgT))) tyFlat_auth6)
    (br (arm w 7 .unit trivial) (br (arm w 8 (.prod DKT (.prod (PB 32) (.prod (PB 32) (PB authMaxWireLen)))) tyFlat_auth8)
    (br (arm w 9 DKT tyFlat_drKey) (br (arm w 10 (.prod (PB 32) (PB 32)) tyFlat_pb2)
      (nserConst regLen_ge13 (dhSecretsT (ℓ := 0) (Pt := Empty)) (bEnc (0 : Nat)) _)))))))))))

theorem authRSer_bits (w : Nat) (π : List Bool) {S : Setup} (q : AuthQuery S) {v : authRT.denote}
    (hv : NoDhSecretsAuth v) : (authRSer w π).bits v = bEnc ((authCodec S).rdec q v) := by
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨dk, rk, ck, msg⟩ | ⟨⟩ | ⟨dk, rk, ck, pt⟩ | _ | ⟨_, _⟩ | _
  all_goals first
    | exact hv.elim | rfl
    | (delta instBitCodecAuthResponse; dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed, flatSer, nserUnit, nserProd, nserBase, sEnc]
       first | (simp only [List.append_nil]; done) | (simp only [List.append_assoc]; done))
    | (delta instBitCodecAuthResponse; dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]
       first | (rw [bundle_flat_bits]; done) | (rw [preKeyMsg_flat_bits]; done) | (rw [drKey_flat_bits]; done))
    | skip
  · have hdk := drKey_flat_bits w [] tyFlat_drKey dk; have hm := preKeyMsg_flat_bits w [] tyFlat_pkm msg; rw [flatSer_bits] at hdk hm
    delta instBitCodecAuthResponse; dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]; rw [flatSer_bits]
    change bEnc (6 : Nat) ++ (((DKT).bitCodec (PqQuerySer.noTbl_of_tyFlat _ tyFlat_drKey)).encode dk ++
      (bEnc rk ++ (bEnc ck ++ (preKeyMsgT.bitCodec (PqQuerySer.noTbl_of_tyFlat _ tyFlat_pkm)).encode msg))) = _
    rw [hdk, hm]; simp only [SignalPqxdh.NativeCodecs.enc, List.append_assoc]
  · have hdk := drKey_flat_bits w [] tyFlat_drKey dk; rw [flatSer_bits] at hdk
    delta instBitCodecAuthResponse; dsimp only [authCodec, authRdec, authRSer, nserBranch, nserBranchBits, idxFlatArm, nserPrefixed]; rw [flatSer_bits]
    change bEnc (8 : Nat) ++ (((DKT).bitCodec (PqQuerySer.noTbl_of_tyFlat _ tyFlat_drKey)).encode dk ++ (bEnc rk ++ (bEnc ck ++ bEnc pt))) = _
    rw [hdk]; simp only [SignalPqxdh.NativeCodecs.enc, List.append_assoc]

theorem authRSer_time_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup} (q : AuthQuery S)
    {v : authRT.denote} (hv : NoDhSecretsAuth v) :
    (authRSer w π).time v ≤ 24 * (bEnc ((authCodec S).rdec q v)).length + 5000 := by
  rw [← authRSer_bits w π q hv]; revert v hv; unfold authRSer
  repeat' (apply nserBranch_time_le_of regLen_ge13 _ _ ?_ ?_ (by (try simp only [List.length_append, List.length_singleton]); omega))
  all_goals first
    | (intro _ h; exact h.elim)
    | (apply idxFlatArm_noNat_time_le_of _ _ (by first | exact trivial | exact noNat_pb2 | exact noNat_bundle | exact noNat_pkm | exact noNat_auth6 | exact noNat_auth8 | exact noNat_drKey)
       (try dsimp only [bundleT, preKeyMsgT, hdrT, drKeyT]); simp only [tyNodes, List.length_append, List.length_singleton]; omega)

theorem authRSer_worstCase_ansCap23_le (w : Nat) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup} (q : AuthQuery S)
    {n : Nat} {v : authRT.denote} (hv : NoDhSecretsAuth v) (hr : (bEnc ((authCodec S).rdec q v)).length ≤ n + 8 * 2 ^ 23 + 2048) :
    30 + (authRSer w π).time v ≤ 24 * n + 1610700000 ∧ 24 * n + 1610700000 ≤ 26 * (n + 1) + 3400000000 := by
  have := authRSer_time_le w hπ q hv; exact ⟨by omega, by omega⟩

theorem sp_authRSer {w N : Nat} (π : List Bool) (o : Nat) (ho : o + (authRSer w π).len ≤ N) :
    SmallP N ((authRSer w π).code o) := by
  revert o ho; unfold authRSer
  repeat (first | refine sp_nserBranch regLen_ge13 _ _ (sp_idxFlatArm _ _ _) ?_ | exact sp_nserConst regLen_ge13 _ _ _)

@[expose] def preSumSer {S : Sig} {w : Nat} {enc : EncFn S} {rt ch : Ty S}
    (rSer : NSerI w enc regLen rt [true]) (chSer : NSerI w enc regLen ch [true]) : NSerI w enc regLen (.sum rt ch) [] :=
  nserSum regLen_ge13 rSer chSer

@[expose] def flatSerLenB {S : Sig} : Ty S → Nat → Nat
  | .unit, _ | .list _, _ | .tbl _, _ => 0 | .bool, d => 2 * d + 29 | .nat, d => 2 * d + 85 | .base _, d => 2 * d + 30
  | .opt t, d => 2 * d + 28 + flatSerLenB t (d + 1) | .prod t u, d => flatSerLenB t (d + 1) + flatSerLenB u (d + 1)
  | .sum t u, d => 2 * d + 28 + flatSerLenB t (d + 1) + flatSerLenB u (d + 1)

theorem flatSer_len_le_B {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t) (π : List Bool), (flatSer (w := w) h13 t ht π).len ≤ flatSerLenB t π.length
  | .unit, _, _ => le_rfl
  | .bool, _, π | .nat, _, π | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, nserNat, nserBase, flatSerLenB]; omega
  | .opt t, ht, π => by
      have hn := navCode_length_le π; have ih := flatSer_len_le_B (w := w) h13 t ht (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, flatSerLenB]; omega
  | .prod t u, ht, π => by
      have ih1 := flatSer_len_le_B (w := w) h13 t ht.1 (π ++ [false]); have ih2 := flatSer_len_le_B (w := w) h13 u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserProd, flatSerLenB]; omega
  | .sum t u, ht, π => by
      have hn := navCode_length_le π; have ih1 := flatSer_len_le_B (w := w) h13 t ht.1 (π ++ [true]); have ih2 := flatSer_len_le_B (w := w) h13 u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2; simp only [flatSer, nserSum, flatSerLenB]; omega
  | .list _, ht, _ | .tbl _, ht, _ => ht.elim

private theorem natToBits_len_le : ∀ k n, n < 2 ^ k → (MainSecurity.natToBits n).length ≤ k
  | 0, n, h => by rw [show n = 0 by omega, MainSecurity.natToBits]; exact Nat.zero_le _
  | _ + 1, 0, _ => by rw [MainSecurity.natToBits]; exact Nat.zero_le _
  | k + 1, n + 1, h => by
      rw [MainSecurity.natToBits]; simp only [List.length_cons]
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have := natToBits_len_le k ((n + 1) / 2) (by omega); omega

private theorem encode_nat_lt16_len {n : Nat} (hn : n < 16) : (bEnc n).length ≤ 10 := by
  rw [BitsWr.encodeNat_length]; have := natToBits_len_le 4 n (by omega); omega

private theorem idxFlatArm_len_le_B (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool) (hidx : idx < 16) :
    (arm w idx t ht (π := π)).len ≤ 120 + flatSerLenB t π.length := by
  have := flatSer_len_le_B (S := pqAtomicSig) (w := w) regLen_ge13 t ht π; have := encode_nat_lt16_len hidx
  simp only [idxFlatArm, nserPrefixed]; omega

private theorem nserBranch_len_le {S : Sig} {w : Nat} {enc : EncFn S} {lenR : Fin numRegs}
    {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true])) {la lb : Nat} (ha : A.len ≤ la) (hb : B.len ≤ lb) :
    (nserBranch h13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have := navCode_length_le π; rw [nserBranch_len]; omega

private theorem keyIndRSer_len_le_of (w : Nat) {π : List Bool} (hπ : π.length ≤ 1) : (keyIndRSer w π).len ≤ 3500 := by
  have e0 := encode_nat_lt16_len (show (0 : Nat) < 16 by omega)
  apply le_trans
  · unfold keyIndRSer; repeat' (first | apply nserBranch_len_le | (apply idxFlatArm_len_le_B; decide) | exact le_refl _)
  · simp only [nserConst, flatSerLenB, List.length_append, List.length_singleton]; omega

private theorem authRSer_len_le_of (w : Nat) {π : List Bool} (hπ : π.length ≤ 1) : (authRSer w π).len ≤ 4800 := by
  have e0 := encode_nat_lt16_len (show (0 : Nat) < 16 by omega)
  apply le_trans
  · unfold authRSer; repeat' (first | apply nserBranch_len_le | (apply idxFlatArm_len_le_B; decide) | exact le_refl _)
  · simp only [nserConst, flatSerLenB, List.length_append, List.length_singleton]; omega

theorem keyIndRSer_root_len_le (w : Nat) : (keyIndRSer w []).len ≤ 3500 := keyIndRSer_len_le_of w (Nat.zero_le 1)
theorem keyIndRSer_pre_len_le (w : Nat) : (keyIndRSer w [true]).len ≤ 3500 := keyIndRSer_len_le_of w le_rfl
theorem authRSer_root_len_le (w : Nat) : (authRSer w []).len ≤ 4800 := authRSer_len_le_of w (Nat.zero_le 1)
theorem authRSer_pre_len_le (w : Nat) : (authRSer w [true]).len ≤ 4800 := authRSer_len_le_of w le_rfl
end RespSer

end Computational.Proofs.WordRAM.Native.PqPhaseLaySer
