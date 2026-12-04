/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Native Word-RAM Wire Sections, Answer Bridges, and Query Serializers for HNDL Primitives

Untrusted, proof-side only (`std3` axioms only). Extends `WireIso`, `PqAnsBridge`, `PqQuerySer`,
and `PqMFTightNoQHM` to the two standard-model Tier-1 HNDL primitive oracles of `HndlAssumptions`:

1. **`BitVec 256` ↔ `List.Vector UInt8 32` exact bit-codec isomorphism (§1):**
   `bv256ToVec32` / `vec32ToBv256` with `BitCodec.encode (bv256ToVec32 k) = BitCodec.encode k`
   bit-for-bit, allowing `hkdfPrfOracle` to pass `BV256` tuples directly through `PqQuerySer.flatSer`
   with zero custom RAM serializer code.
2. **DSL challenger interfaces `pqKemCcaIface` and `pqHkdfPrfIface` (§2):**
   Built via `SignalPqxdh.Costed.pqAuthChalIface` over `AuthPTag ⊕ Unit` (`kemCcaSpec`) and
   `AuthPTag ⊕ Bool` (`hkdfPrfSpec`).
3. **`WireSec`, `BridgeCompatJ`, `PqIfaceAnsBridge`, `PqIfaceQuerySer`, and `QuerySerNoQHM` (§3–§5):**
   Unconditional right-inverse wire sections, native answer layouts (`layWB = 0`, `layNoNat = true`,
   `layK ≤ 535`, `layPbSmall = true`, `desLen ≤ 310`), and macro-free query serializers for both
   `pqKemCcaIface` and `pqHkdfPrfIface`.
4. **Transducer wire specs, honest predicates, `ShortAnsNonemptyAt`, and `InSec` lifting (§6):**
   `hndlKemCcaWire`, `hndlHkdfPrfWire`, `KemCcaInHonest`, `KemCcaAnsHonest`, `HkdfPrfAnsHonest`,
   `kemCcaChalPreds`, `hkdfPrfChalPreds`, `shortAnsNonemptyAt_kemCcaSpec`,
   `shortAnsNonemptyAt_hkdfPrfSpec`, `le_inSecKemIndCca`, and `le_inSecHkdfPrf`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec RAMWordWindow ShortAnsAt TargetWireBridge
  TransducerWireSpec ansBudgetSum nativeWire)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (AtomicSort BV256 Iface PB PTag Sig SigCodec Ty drKeyOfV drKeyT drKeyV
  pqAtomicSig)
open _root_.SignalPqxdh (Bytes DRKey PrimBaseSpec PrimQuery Primitives kyberCtLen kyberPkLen
  primSpec word256ToBytes)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecDRKey instBitCodecPrimAnswer
  instBitCodecPrimQuery instBitCodecPrimSigma)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfNativeRAMWithin HkdfPrfQuery
  InSecHkdfPrf InSecKemIndCca KemCcaQuery KemIndCca KemIndCcaAdv KemIndCcaNativeRAMWithin
  hkdfPrfAnsBudget hkdfPrfSpec instBitCodecHkdfPrfQuery instBitCodecHkdfPrfSigma
  instBitCodecKemCcaQuery instBitCodecKemCcaSigma kemCcaAnsBudget kemCcaSpec)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (bytesToKey32_keyToBytes32 keyToBytes32_bytesToKey32
  ofU8_word256ToBytes)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len shortAnsAt_sigmaCodec_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (QuerySerNoQHM noQHM_flatSer
  noQHM_nserBase noQHM_nserPrefixed noQHM_pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec authPTagOfPrim
  authPTag_enc_ofPrim)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (pqPrimAnsBudget_eq_primAnsBudget)
open Computational.Proofs.WordRAM.Native.DesCost (layK layWB)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge assocEmb authPTagAnsFwd
  authPTagK_le authPTagLay authPTagLay_layEnc_primAnswer authPTagLay_layK authPTagLay_layOK
  authPTagLay_layWB authPTagLay_noNat authPTag_ansFwd_dec authPTag_dec_ansFwd pbLay_layEnc
  primAnsEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc layEnc_opt_codec layOK_opt_all pbLay
  pb_layOK ptagLay_layEnc_hkdf)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer authPTagLay_desLen_le
  authPTagLay_pbSmall desLen_le_of_lay flatSer flatSer_bits flatSer_len_le flatSer_time_bits_noNat_le'
  flatSer_time_le layDesLen layPbSmall prefFalse_authLen prefFalse_authTime prefFalse_authTimeBits
  regQ_ge_13 sp_authPTagDomSer sp_flatSer sp_nserPrefixed)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserBase nserPrefixed)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)

/-! ## §1. `BitVec 256` ↔ `List.Vector UInt8 32` Exact Bit-Codec Isomorphism -/

/-- Convert a 256-bit word into a 32-byte `List.Vector UInt8 32` in little-endian byte order
(matching `word256ToBytes` and `BitCodec (BitVec 256)` bit-for-bit). -/
@[expose] def bv256ToVec32 (k : BitVec 256) : List.Vector UInt8 32 :=
  ⟨word256ToBytes k, by simp [word256ToBytes]⟩

/-- Convert a 32-byte `List.Vector UInt8 32` into a `BitVec 256` via `bytesToKey32`
(matching `AtomicPureOp.pbytesToBv256`). -/
@[expose] def vec32ToBv256 (v : List.Vector UInt8 32) : BitVec 256 :=
  bytesToKey32 (v.toList.map fun b => b.toBitVec)

theorem bv256ToVec32_toList (k : BitVec 256) :
    (bv256ToVec32 k).toList = word256ToBytes k := rfl

private theorem map_toBitVec_word256ToBytes (k : BitVec 256) :
    (word256ToBytes k).map UInt8.toBitVec = keyToBytes32 k :=
  ofU8_word256ToBytes k

theorem vec32ToBv256_bv256ToVec32 (k : BitVec 256) :
    vec32ToBv256 (bv256ToVec32 k) = k := by
  unfold vec32ToBv256 bv256ToVec32
  change bytesToKey32 ((word256ToBytes k).map UInt8.toBitVec) = k
  rw [map_toBitVec_word256ToBytes, bytesToKey32_keyToBytes32]

theorem word256ToBytes_bytesToKey32 (bs : Bytes) (hbs : bs.length = 32) :
    word256ToBytes (bytesToKey32 (bs.map UInt8.toBitVec)) = bs := by
  have hmap : (word256ToBytes (bytesToKey32 (bs.map UInt8.toBitVec))).map UInt8.toBitVec =
      bs.map UInt8.toBitVec := by
    rw [map_toBitVec_word256ToBytes, keyToBytes32_bytesToKey32 _ (by simp [hbs])]
  refine List.ext_getElem (by simp [word256ToBytes, hbs]) fun j h1 h2 => ?_
  have hj := congrArg (fun l => l[j]?) hmap
  have h1' : j < ((word256ToBytes (bytesToKey32 (bs.map UInt8.toBitVec))).map UInt8.toBitVec).length := by
    rw [List.length_map]; exact h1
  have h2' : j < (bs.map UInt8.toBitVec).length := by rw [List.length_map]; exact h2
  rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hj
  simp only [List.getElem_map, Option.some.injEq] at hj
  exact UInt8.toBitVec_inj.mp hj

theorem bv256ToVec32_vec32ToBv256 (v : List.Vector UInt8 32) :
    bv256ToVec32 (vec32ToBv256 v) = v := by
  apply List.Vector.toList_injective
  exact word256ToBytes_bytesToKey32 v.toList v.toList_length

/-- **Exact bit-level equality between `BitCodec (List.Vector UInt8 32)` and `BitCodec (BitVec 256)`
along `bv256ToVec32`:** enables zero-custom-RAM serialization of `HkdfPrfQuery` via `flatSer`! -/
theorem encode_bv256ToVec32 (k : BitVec 256) :
    BitCodec.encode (bv256ToVec32 k) = BitCodec.encode k := by
  have hFlatLen : ((word256ToBytes k).flatMap BitCodec.encode).length = 256 := by
    rw [List.length_flatMap]
    have hmap : (word256ToBytes k).map (fun b : UInt8 => (BitCodec.encode b).length) =
        List.replicate 32 8 := by
      refine List.ext_getElem (by simp [word256ToBytes]) fun i h1 h2 => ?_
      simp
    rw [hmap, List.sum_replicate]; decide
  have hEncLen : (BitCodec.encode k).length = 256 := by
    change (List.ofFn fun (i : Fin 256) => k.getLsbD i.val).length = 256
    exact List.length_ofFn
  change (word256ToBytes k).flatMap BitCodec.encode = BitCodec.encode k
  refine List.ext_getElem (by rw [hFlatLen, hEncLen]) fun i h1 h2 => ?_
  have hi256 : i < 256 := by omega
  have hj : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hFlatLenAll : ∀ bs : List UInt8, (bs.flatMap BitCodec.encode).length = 8 * bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b rest ih =>
        rw [List.flatMap_cons, List.length_append,
          Computational.Proofs.WordRAM.Native.PqLay.uint8_encode_length, ih]
        simp; omega
  have hFlatGet : ∀ (bs : List UInt8) (m : ℕ) (hm : m < (bs.flatMap BitCodec.encode).length),
      (bs.flatMap BitCodec.encode)[m]'hm =
        (BitCodec.encode (bs[m / 8]'(by have := hFlatLenAll bs; omega)))[m % 8]'(by
          rw [Computational.Proofs.WordRAM.Native.PqLay.uint8_encode_length]; omega) := by
    intro bs
    induction bs with
    | nil => intro m hm; simp at hm
    | cons b rest ih =>
        intro m hm
        simp only [List.flatMap_cons]
        have hb8 : (BitCodec.encode b).length = 8 :=
          Computational.Proofs.WordRAM.Native.PqLay.uint8_encode_length b
        by_cases hm8 : m < 8
        · rw [List.getElem_append_left (by omega)]
          have hd0 : m / 8 = 0 := Nat.div_eq_of_lt hm8
          have hmod : m % 8 = m := Nat.mod_eq_of_lt hm8
          simp only [hd0, hmod, List.getElem_cons_zero]
        · rw [List.getElem_append_right (by omega)]
          have hsub := ih (m - 8) (by simp only [List.flatMap_cons, List.length_append, hb8] at hm; omega)
          have hidx : m - (BitCodec.encode b).length = m - 8 := by rw [hb8]
          have hd : m / 8 = (m - 8) / 8 + 1 := by omega
          have hmod : (m - 8) % 8 = m % 8 := by omega
          have hge : (List.flatMap BitCodec.encode rest)[m - (BitCodec.encode b).length]'(by
              simp only [List.flatMap_cons, List.length_append, hb8] at hm; omega) =
              (List.flatMap BitCodec.encode rest)[m - 8]'(by
              simp only [List.flatMap_cons, List.length_append, hb8] at hm; omega) := by
            congr 1
          rw [hge, hsub]
          simp only [hd, hmod, List.getElem_cons_succ]
  rw [hFlatGet (word256ToBytes k) i h1]
  have hByteBv : ((word256ToBytes k)[i / 8]'(by simp [word256ToBytes, hj])).toBitVec =
      k.extractLsb' (8 * (i / 8)) 8 := by
    have hmap := congrArg (fun l => l[i / 8]?) (map_toBitVec_word256ToBytes k)
    have h1' : i / 8 < ((word256ToBytes k).map UInt8.toBitVec).length := by
      simp [word256ToBytes, hj]
    have h2' : i / 8 < (keyToBytes32 k).length := by simp [keyToBytes32, hj]
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hmap
    simp only [List.getElem_map, keyToBytes32, List.getElem_ofFn, Option.some.injEq] at hmap
    exact hmap
  simp only [BitCodec.encode, List.getElem_ofFn, hByteBv, BitVec.getLsbD_extractLsb', hr,
    decide_true, Bool.true_and, Nat.div_add_mod]

theorem encode_bv256_len (k : BitVec 256) : (BitCodec.encode k).length = 256 := by
  change (List.ofFn fun (i : Fin 256) => k.getLsbD i.val).length = 256
  exact List.length_ofFn

/-! ## §2. DSL Challenger Interfaces (`pqKemCcaIface`, `pqHkdfPrfIface`) -/

/-- Kyber-1024 IND-CCA2 decapsulation challenger oracle (`kemCcaSpec`). -/
@[expose] def kemCcaOracle : ChallengerOracle where
  ι := KemCcaQuery
  spec := kemCcaSpec
  Tag := Unit
  dom := fun _ => PB 1568
  cod := fun _ => .opt (PB 32)
  enc := fun _ ct => .decaps ct
  dec := fun _ _ r => r
  qCost := fun _ => 1601

/-- Target interface on `PrimBaseSpec + kemCcaSpec` over `AuthPTag ⊕ Unit` and `pqAtomicSamplers`. -/
@[expose, reducible] def pqKemCcaIface : Iface pqAtomicSig (PrimBaseSpec + kemCcaSpec) :=
  pqAuthChalIface kemCcaOracle

/-- Standard-model PQXDH handshake HKDF PRF challenger oracle (`hkdfPrfSpec`):
`false` = `.eval3` (3 DH outputs, 3×`BV256`), `true` = `.eval4` (4 DH outputs, 4×`BV256`). -/
@[expose] def hkdfPrfOracle : ChallengerOracle where
  ι := HkdfPrfQuery
  spec := hkdfPrfSpec
  Tag := Bool
  dom
    | false => .prod BV256 (.prod BV256 BV256)
    | true => .prod BV256 (.prod BV256 (.prod BV256 BV256))
  cod := fun _ => drKeyT (ℓ := 0) (Pt := Empty)
  enc
    | false, (d1, d2, d3) => .eval3 (bv256ToVec32 d1) (bv256ToVec32 d2) (bv256ToVec32 d3)
    | true, (d1, d2, d3, d4) =>
        .eval4 (bv256ToVec32 d1) (bv256ToVec32 d2) (bv256ToVec32 d3) (bv256ToVec32 d4)
  dec := fun _ _ dk => drKeyV (ℓ := 0) (Pt := Empty) dk
  qCost
    | false => 193
    | true => 225

/-- Target interface on `PrimBaseSpec + hkdfPrfSpec` over `AuthPTag ⊕ Bool` and `pqAtomicSamplers`. -/
@[expose, reducible] def pqHkdfPrfIface : Iface pqAtomicSig (PrimBaseSpec + hkdfPrfSpec) :=
  pqAuthChalIface hkdfPrfOracle

/-! ## §3. Right-Inverse Wire Sections (`WireSec` + `BridgeCompatJ`) -/

/-- Native-to-DSL wire section for `pqKemCcaIface` ↔ `primSpec + kemCcaSpec`. -/
@[expose] def pqKemCcaWireSec :
    WireSec (primSpec + kemCcaSpec) (PrimBaseSpec + kemCcaSpec) pqKemCcaIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr (), ct => .inr (.decaps ct)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrim q).1, (authPTagOfPrim q).2⟩
    | .inr (.decaps ct) => ⟨.inr (), ct⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrim q)
    | .inr (.decaps _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr (), _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr (), _, a => a
  fwd_back
    | .inl t, x, a => authPTag_ansFwd_dec t x a
    | .inr (), _, _ => rfl

theorem pqKemCca_bridgeCompat :
    @BridgeCompatJ _ _ _ pqKemCcaIface pqKemCcaWireSec.domCodec pqKemCcaWireSec.pairCodec
      _ _ _ _ pqKemCcaWireSec.wireIso (unifAssocBridge primSpec kemCcaSpec) :=
  pqKemCcaWireSec.bridgeCompat (unifAssocBridge primSpec kemCcaSpec) (fun _ => rfl) <| by
    rintro (t | ⟨⟩) x <;> rfl

/-- Native-to-DSL wire section for `pqHkdfPrfIface` ↔ `primSpec + hkdfPrfSpec`. -/
@[expose] def pqHkdfPrfWireSec :
    WireSec (primSpec + hkdfPrfSpec) (PrimBaseSpec + hkdfPrfSpec) pqHkdfPrfIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr c, x => .inr (hkdfPrfOracle.enc c x)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrim q).1, (authPTagOfPrim q).2⟩
    | .inr (.eval3 d1 d2 d3) =>
        ⟨.inr false, (vec32ToBv256 d1, vec32ToBv256 d2, vec32ToBv256 d3)⟩
    | .inr (.eval4 d1 d2 d3 d4) =>
        ⟨.inr true, (vec32ToBv256 d1, vec32ToBv256 d2, vec32ToBv256 d3, vec32ToBv256 d4)⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrim q)
    | .inr (.eval3 d1 d2 d3) => by
        show Sum.inr (HkdfPrfQuery.eval3 (bv256ToVec32 (vec32ToBv256 d1))
          (bv256ToVec32 (vec32ToBv256 d2)) (bv256ToVec32 (vec32ToBv256 d3))) = _
        rw [bv256ToVec32_vec32ToBv256, bv256ToVec32_vec32ToBv256, bv256ToVec32_vec32ToBv256]
    | .inr (.eval4 d1 d2 d3 d4) => by
        show Sum.inr (HkdfPrfQuery.eval4 (bv256ToVec32 (vec32ToBv256 d1))
          (bv256ToVec32 (vec32ToBv256 d2)) (bv256ToVec32 (vec32ToBv256 d3))
          (bv256ToVec32 (vec32ToBv256 d4))) = _
        rw [bv256ToVec32_vec32ToBv256, bv256ToVec32_vec32ToBv256,
          bv256ToVec32_vec32ToBv256, bv256ToVec32_vec32ToBv256]
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => drKeyOfV (ℓ := 0) (Pt := Empty) y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => drKeyV (ℓ := 0) (Pt := Empty) a
  fwd_back
    | .inl t, x, a => authPTag_ansFwd_dec t x a
    | .inr _, _, a => by cases a; rfl

theorem pqHkdfPrf_bridgeCompat :
    @BridgeCompatJ _ _ _ pqHkdfPrfIface pqHkdfPrfWireSec.domCodec pqHkdfPrfWireSec.pairCodec
      _ _ _ _ pqHkdfPrfWireSec.wireIso (unifAssocBridge primSpec hkdfPrfSpec) :=
  pqHkdfPrfWireSec.bridgeCompat (unifAssocBridge primSpec hkdfPrfSpec) (fun _ => rfl) <| by
    rintro (t | c) x <;> rfl

/-! ## §4. Native Answer Bridges (`PqIfaceAnsBridge`) -/

/-- Codomain layout of `pqKemCcaIface`. -/
@[expose] def pqKemCcaCodLay : (g : pqKemCcaIface.Tag) → Lay (pqKemCcaIface.cod g)
  | .inl t => authPTagLay t
  | .inr () => .opt (pbLay (ℓ := 0) (Pt := Empty) 32)

/-- Codomain layout of `pqHkdfPrfIface`. -/
@[expose] def pqHkdfPrfCodLay : (g : pqHkdfPrfIface.Tag) → Lay (pqHkdfPrfIface.cod g)
  | .inl t => authPTagLay t
  | .inr _ => .prod (pbLay (ℓ := 0) (Pt := Empty) 32)
      (.prod (pbLay (ℓ := 0) (Pt := Empty) 32) (pbLay (ℓ := 0) (Pt := Empty) 32))

/-- Native answer bit encoder on `primSpec + kemCcaSpec`. -/
@[expose] def primKemCcaAnsEnc :
    (q : (primSpec + kemCcaSpec).Domain) → (primSpec + kemCcaSpec).Range q → List Bool
  | .inl q, a => primAnsEnc q a
  | .inr _, a => (inferInstance : BitCodec (Option Bytes)).encode a

/-- Native answer bit encoder on `primSpec + hkdfPrfSpec`. -/
@[expose] def primHkdfPrfAnsEnc :
    (q : (primSpec + hkdfPrfSpec).Domain) → (primSpec + hkdfPrfSpec).Range q → List Bool
  | .inl q, a => primAnsEnc q a
  | .inr _, a => instBitCodecDRKey.encode a

theorem primKemCca_sigma_split (q : (primSpec + kemCcaSpec).Domain)
    (a : (primSpec + kemCcaSpec).Range q) :
    BitCodec.encode
        (⟨q, a⟩ : Σ q' : (primSpec + kemCcaSpec).Domain, (primSpec + kemCcaSpec).Range q') =
      BitCodec.encode q ++ primKemCcaAnsEnc q a := by
  rcases q with _ | _ <;> rfl

theorem primHkdfPrf_sigma_split (q : (primSpec + hkdfPrfSpec).Domain)
    (a : (primSpec + hkdfPrfSpec).Range q) :
    BitCodec.encode
        (⟨q, a⟩ : Σ q' : (primSpec + hkdfPrfSpec).Domain, (primSpec + hkdfPrfSpec).Range q') =
      BitCodec.encode q ++ primHkdfPrfAnsEnc q a := by
  rcases q with _ | _ <;> rfl

/-- Native answer bridge for `pqKemCcaIface` over `primSpec + kemCcaSpec`. -/
@[expose] def pqKemCcaAnsBridge :
    PqIfaceAnsBridge pqKemCcaIface (primSpec + kemCcaSpec) where
  codLay := pqKemCcaCodLay
  toQ := pqKemCcaWireSec.toQ
  emb := assocEmb
  ansBack := pqKemCcaWireSec.ansBack
  ansFwd := pqKemCcaWireSec.ansFwd
  ansEnc := primKemCcaAnsEnc
  enc_eq := by rintro (t | ⟨⟩) x <;> rfl
  dec_heq := by rintro (t | ⟨⟩) x <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr () => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr () => rfl
  layK_le
    | .inl t => authPTagLay_layK t ▸ authPTagK_le t
    | .inr () => by decide
  layOK_all
    | .inl t, v => authPTagLay_layOK t v
    | .inr (), v => layOK_opt_all (aEnc 0 Empty) (pbLay 32) (pb_layOK 32) v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr (), _, _ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr (), _, _ => rfl
  layEnc_ansBack
    | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a
    | .inr (), _, a =>
        layEnc_opt_codec (aEnc 0 Empty) (pbLay 32) (inferInstance : BitCodec Bytes)
          (pbLay_layEnc 32) a
  sigma_split := primKemCca_sigma_split

/-- Native answer bridge for `pqHkdfPrfIface` over `primSpec + hkdfPrfSpec`. -/
@[expose] def pqHkdfPrfAnsBridge :
    PqIfaceAnsBridge pqHkdfPrfIface (primSpec + hkdfPrfSpec) where
  codLay := pqHkdfPrfCodLay
  toQ := pqHkdfPrfWireSec.toQ
  emb := assocEmb
  ansBack := pqHkdfPrfWireSec.ansBack
  ansFwd := pqHkdfPrfWireSec.ansFwd
  ansEnc := primHkdfPrfAnsEnc
  enc_eq := by rintro (t | c) x <;> rfl
  dec_heq := by rintro (t | c) x <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr _ => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr _ => rfl
  layK_le
    | .inl t => authPTagLay_layK t ▸ authPTagK_le t
    | .inr _ => by
        change layK (Lay.prod (pbLay (ℓ := 0) (Pt := Empty) 32)
          (.prod (pbLay (ℓ := 0) (Pt := Empty) 32) (pbLay (ℓ := 0) (Pt := Empty) 32))) ≤ 535
        decide
  layOK_all
    | .inl t, v => authPTagLay_layOK t v
    | .inr _, v =>
        Computational.Proofs.WordRAM.Native.PqLay.ptagLay_layOK (ℓ := 0) (Pt := Empty)
          (.hkdfDerive96 1) v
  back_fwd
    | .inl t, x, y => authPTag_dec_ansFwd t x y
    | .inr _, _, ⟨_, _, _⟩ => rfl
  fwd_back
    | .inl t, x, a => authPTag_ansFwd_dec t x a
    | .inr _, _, ⟨_, _, _⟩ => rfl
  layEnc_ansBack
    | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a
    | .inr _, _, ⟨rk, ck, pk⟩ =>
        ptagLay_layEnc_hkdf (ℓ := 0) (Pt := Empty) 1 rk ck pk
  sigma_split := primHkdfPrf_sigma_split

/-! ## §5. Native Query Serializers (`PqIfaceQuerySer` + `QuerySerNoQHM`) -/

theorem optPbLay32_desLen_le :
    layDesLen (Lay.opt (pbLay (ℓ := 0) (Pt := Empty) 32)) ≤ 301 := by decide

theorem drKeyLay_desLen_le :
    layDesLen (Lay.prod (pbLay (ℓ := 0) (Pt := Empty) 32)
      (.prod (pbLay (ℓ := 0) (Pt := Empty) 32) (pbLay (ℓ := 0) (Pt := Empty) 32))) ≤ 301 := by
  decide

theorem pref_flat_len_le' {S : Sig} [SigCodec S] {w B : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t) (k : Nat)
    (hn : tyNodes t ≤ k) (hB : 12 * pre.length + k * (2 * k + 53) ≤ B) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).len ≤ B := by
  have h1 := flatSer_len_le (w := w) h13 t hf []
  have h2 : tyNodes t * (2 * tyNodes t + 53) ≤ k * (2 * k + 53) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_nil, Nat.zero_add] at h1 ⊢; omega

theorem pref_flat_time_le' {S : Sig} [SigCodec S] {w B : Nat} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t)
    (hno : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl t) (k : Nat)
    (hn : tyNodes t ≤ k) (hB : 16 * pre.length + k * (2 * k + 20) ≤ B) (x : t.denote) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).time x ≤
      48 * (t.wordEnc w x).length * w + B := by
  have h1 := flatSer_time_le hw h13 t hf hno [] x
  have h2 : tyNodes t * (2 * tyNodes t + 20) ≤ k * (2 * k + 20) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_nil, Nat.zero_add] at h1 ⊢; omega

theorem pref_flat_time_bits_le' {S : Sig} [SigCodec S] {w B : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t)
    (hno : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl t) (k : Nat)
    (hn : tyNodes t ≤ k) (hB : k * (2 * k + 20) ≤ B) (x : t.denote) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).time x ≤
      24 * ((nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).bits x).length + B := by
  have h1 := flatSer_time_bits_noNat_le' (w := w) h13 t hf hno [] x
  have h2 : tyNodes t * (2 * tyNodes t + 20) ≤ k * (2 * k + 20) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_append, List.length_nil, Nat.zero_add] at h1 ⊢; omega

/-- Native query serializer for `pqKemCcaIface` (`0 < w`). -/
@[expose] def pqKemCcaQuerySer {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySer pqKemCcaAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false]
        (Computational.Proofs.WordRAM.Native.PqQuerySer.authPTagDomSer regQ_ge_13 t)
    | .inr () => nserPrefixed regQ_ge_13 [true]
        (nserBase (S := pqAtomicSig) regQ_ge_13 (AtomicSort.pbytes 1568) [])
  bits_eq
    | .inl t, x => congrArg (false :: ·)
        (Computational.Proofs.WordRAM.Native.PqQuerySer.authPTagDomSer_bits regQ_ge_13 t x)
    | .inr (), _ => rfl
  len_le
    | .inl t => prefFalse_authLen t
    | .inr () => by change 12 * 1 + (1 + 28) ≤ 800; decide
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho
        (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr (), o, ho => sp_nserPrefixed regQ_ge_13 [true] _ o ho (fun o' ho' =>
        sp_flatSer (S := pqAtomicSig) regQ_ge_13 (.base (AtomicSort.pbytes 1568))
          trivial [] o' ho')
  time_le
    | .inl t, x => prefFalse_authTime hw t x
    | .inr (), ct => by
        have hf : (nserBase (S := pqAtomicSig) (w := w) regQ_ge_13
            (AtomicSort.pbytes 1568) []).time ct ≤
            48 * ((pqKemCcaIface.dom (.inr ())).wordEnc w ct).length * w +
              1 * (2 * (0 + 1) + 20) :=
          flatSer_time_le (S := pqAtomicSig) hw regQ_ge_13
            (.base (AtomicSort.pbytes 1568)) trivial trivial [] ct
        change 16 * 1 + _ ≤ _
        omega
  time_bits_le
    | .inl t, x => prefFalse_authTimeBits t x
    | .inr (), ct => by
        have := flatSer_time_bits_noNat_le' (S := pqAtomicSig) (w := w) regQ_ge_13
          (.base (AtomicSort.pbytes 1568)) trivial trivial [] ct
        change 16 * 1 + _ ≤ 24 * (true :: (flatSer (S := pqAtomicSig) (w := w) regQ_ge_13
          (.base (AtomicSort.pbytes 1568)) trivial []).bits ct).length + 6850
        simp only [List.length_cons, List.length_nil, Nat.zero_add, tyNodes, flatSer] at this ⊢
        omega
  cod_pbSmall
    | .inl t => authPTagLay_pbSmall t
    | .inr () => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr () => desLen_le_of_lay hw' _ _ rfl optPbLay32_desLen_le

theorem noQHM_pqKemCcaQuerySer {w : Nat} (hw : 0 < w) :
    QuerySerNoQHM (pqKemCcaQuerySer hw) := by
  rintro (t | ⟨⟩)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_nserBase regQ_ge_13 _ _)

/-- Challenger query serializer for `hkdfPrfOracle` (prefixed with `true :: enc (0/1 : Nat)`). -/
@[expose] def hkdfPrfChalSer {w : Nat} :
    (c : Bool) → NSerI w sEnc regQ (hkdfPrfOracle.dom c) []
  | false => nserPrefixed regQ_ge_13 (true :: BitCodec.encode (0 : Nat))
      (flatSer regQ_ge_13 (hkdfPrfOracle.dom false) ⟨trivial, trivial, trivial⟩ [])
  | true => nserPrefixed regQ_ge_13 (true :: BitCodec.encode (1 : Nat))
      (flatSer regQ_ge_13 (hkdfPrfOracle.dom true) ⟨trivial, trivial, trivial, trivial⟩ [])

theorem hkdfPrfChalSer_bits {w : Nat} :
    ∀ (c : Bool) (x : (hkdfPrfOracle.dom c).denote),
      (hkdfPrfChalSer (w := w) c).bits x =
        BitCodec.encode (Sum.inr (hkdfPrfOracle.enc c x) : (primSpec + hkdfPrfSpec).Domain)
  | false, (d1, d2, d3) => by
      change (true :: BitCodec.encode (0 : Nat)) ++
        (BitCodec.encode d1 ++ (BitCodec.encode d2 ++ BitCodec.encode d3)) =
        true :: (((BitCodec.encode (0 : Nat) ++ BitCodec.encode (bv256ToVec32 d1)) ++
          BitCodec.encode (bv256ToVec32 d2)) ++ BitCodec.encode (bv256ToVec32 d3))
      rw [encode_bv256ToVec32, encode_bv256ToVec32, encode_bv256ToVec32]
      simp [List.append_assoc]
  | true, (d1, d2, d3, d4) => by
      change (true :: BitCodec.encode (1 : Nat)) ++
        (BitCodec.encode d1 ++ (BitCodec.encode d2 ++ (BitCodec.encode d3 ++ BitCodec.encode d4))) =
        true :: ((((BitCodec.encode (1 : Nat) ++ BitCodec.encode (bv256ToVec32 d1)) ++
          BitCodec.encode (bv256ToVec32 d2)) ++ BitCodec.encode (bv256ToVec32 d3)) ++
          BitCodec.encode (bv256ToVec32 d4))
      rw [encode_bv256ToVec32, encode_bv256ToVec32, encode_bv256ToVec32, encode_bv256ToVec32]
      simp [List.append_assoc]

theorem enc_zero_len : (BitCodec.encode (0 : Nat)).length ≤ 2 := by
  rw [Computational.Proofs.WordRAM.Native.BitsWr.encodeNat_length]
  have : (_root_.MainSecurity.natToBits 0).length = 0 := by simp [_root_.MainSecurity.natToBits]
  omega

theorem enc_one_len : (BitCodec.encode (1 : Nat)).length ≤ 4 := by
  rw [Computational.Proofs.WordRAM.Native.BitsWr.encodeNat_length]
  have : (_root_.MainSecurity.natToBits 1).length = 1 := by simp [_root_.MainSecurity.natToBits]
  omega

/-- Native query serializer for `pqHkdfPrfIface` (`0 < w`). -/
@[expose] def pqHkdfPrfQuerySer {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySer pqHkdfPrfAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false]
        (Computational.Proofs.WordRAM.Native.PqQuerySer.authPTagDomSer regQ_ge_13 t)
    | .inr c => hkdfPrfChalSer c
  bits_eq
    | .inl t, x => congrArg (false :: ·)
        (Computational.Proofs.WordRAM.Native.PqQuerySer.authPTagDomSer_bits regQ_ge_13 t x)
    | .inr c, x => hkdfPrfChalSer_bits c x
  len_le
    | .inl t => prefFalse_authLen t
    | .inr false =>
        pref_flat_len_le' regQ_ge_13 (true :: BitCodec.encode (0 : Nat)) (hkdfPrfOracle.dom false)
          ⟨trivial, trivial, trivial⟩ 5 le_rfl
          (le_trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left 12 (Nat.succ_le_succ enc_zero_len)) _) (by decide))
    | .inr true =>
        pref_flat_len_le' regQ_ge_13 (true :: BitCodec.encode (1 : Nat)) (hkdfPrfOracle.dom true)
          ⟨trivial, trivial, trivial, trivial⟩ 7 le_rfl
          (le_trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left 12 (Nat.succ_le_succ enc_one_len)) _) (by decide))
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho
        (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr false, o, ho => sp_nserPrefixed regQ_ge_13 _ _ o ho
        (fun o' ho' => sp_flatSer regQ_ge_13 (hkdfPrfOracle.dom false)
          ⟨trivial, trivial, trivial⟩ [] o' ho')
    | .inr true, o, ho => sp_nserPrefixed regQ_ge_13 _ _ o ho
        (fun o' ho' => sp_flatSer regQ_ge_13 (hkdfPrfOracle.dom true)
          ⟨trivial, trivial, trivial, trivial⟩ [] o' ho')
  time_le
    | .inl t, x => prefFalse_authTime hw t x
    | .inr false, x =>
        pref_flat_time_le' hw regQ_ge_13 (true :: BitCodec.encode (0 : Nat))
          (hkdfPrfOracle.dom false) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ 5 le_rfl
          (le_trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left 16 (Nat.succ_le_succ enc_zero_len)) _) (by decide)) x
    | .inr true, x =>
        pref_flat_time_le' hw regQ_ge_13 (true :: BitCodec.encode (1 : Nat))
          (hkdfPrfOracle.dom true) ⟨trivial, trivial, trivial, trivial⟩
          ⟨trivial, trivial, trivial, trivial⟩ 7 le_rfl
          (le_trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left 16 (Nat.succ_le_succ enc_one_len)) _) (by decide)) x
  time_bits_le
    | .inl t, x => prefFalse_authTimeBits t x
    | .inr false, x => by
        change (hkdfPrfChalSer (w := w) false).time x ≤
          24 * (BitCodec.encode (Sum.inr (hkdfPrfOracle.enc false x) :
            (primSpec + hkdfPrfSpec).Domain)).length + 6850
        rw [← hkdfPrfChalSer_bits (w := w) false x]
        exact pref_flat_time_bits_le' regQ_ge_13 (true :: BitCodec.encode (0 : Nat))
          (hkdfPrfOracle.dom false) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ 5 le_rfl
          (by decide) x
    | .inr true, x => by
        change (hkdfPrfChalSer (w := w) true).time x ≤
          24 * (BitCodec.encode (Sum.inr (hkdfPrfOracle.enc true x) :
            (primSpec + hkdfPrfSpec).Domain)).length + 6850
        rw [← hkdfPrfChalSer_bits (w := w) true x]
        exact pref_flat_time_bits_le' regQ_ge_13 (true :: BitCodec.encode (1 : Nat))
          (hkdfPrfOracle.dom true) ⟨trivial, trivial, trivial, trivial⟩
          ⟨trivial, trivial, trivial, trivial⟩ 7 le_rfl (by decide) x
  cod_pbSmall
    | .inl t => authPTagLay_pbSmall t
    | .inr _ => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr _ => desLen_le_of_lay hw' _ _ rfl drKeyLay_desLen_le

theorem noQHM_pqHkdfPrfQuerySer {w : Nat} (hw : 0 < w) :
    QuerySerNoQHM (pqHkdfPrfQuerySer hw) := by
  rintro (t | (⟨⟩ | ⟨⟩))
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)

/-! ## §6. Transducer Wire Specs, Honest Predicates, `ShortAnsNonemptyAt`, & `InSec` Lifting -/

/-- Native `TransducerWireSpec` for `KemIndCca` (`In = Bytes × Bytes × Bytes`, `Out = Bool`). -/
@[expose] def hndlKemCcaWire {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + kemCcaSpec) (PrimBaseSpec + kemCcaSpec)
      (Bytes × Bytes × Bytes) Unit Bool Bool where
  cIn := nativeWire ([], [], [])
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifAssocBridge primSpec kemCcaSpec

/-- Native `TransducerWireSpec` for `HkdfPrf` (`In = Unit`, `Out = Bool`). -/
@[expose] def hndlHkdfPrfWire {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + hkdfPrfSpec) (PrimBaseSpec + hkdfPrfSpec)
      Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifAssocBridge primSpec hkdfPrfSpec

/-- Honest challenge input predicate for `KemIndCca`: `(pk, ctStar, ssStar)` of lengths
`(kyberPkLen, kyberCtLen, 32)`. -/
@[expose] def KemCcaInHonest (x : Bytes × Bytes × Bytes) : Prop :=
  x.1.length = kyberPkLen ∧ x.2.1.length = kyberCtLen ∧ x.2.2.length = 32

/-- Honest oracle answer predicate on `primSpec + kemCcaSpec`. -/
@[expose] def KemCcaAnsHonest :
    (q : (primSpec + kemCcaSpec).Domain) → (primSpec + kemCcaSpec).Range q → Prop
  | .inl q, u => PrimAnsHonest q u
  | .inr _, none => True
  | .inr _, some ss => ss.length = 32

/-- Honest oracle answer predicate on `primSpec + hkdfPrfSpec`. -/
@[expose] def HkdfPrfAnsHonest :
    (q : (primSpec + hkdfPrfSpec).Domain) → (primSpec + hkdfPrfSpec).Range q → Prop
  | .inl q, u => PrimAnsHonest q u
  | .inr _, dk => dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32

/-- 2-class query predicates on `primSpec + kemCcaSpec`: class 0 = `decaps`, class 1 = `prim`. -/
@[expose] def kemCcaChalPreds : Fin 2 → (primSpec + kemCcaSpec).Domain → Bool :=
  ![fun q => q.isRight, fun q => q.isLeft]

/-- 2-class query predicates on `primSpec + hkdfPrfSpec`: class 0 = `prf`, class 1 = `prim`. -/
@[expose] def hkdfPrfChalPreds : Fin 2 → (primSpec + hkdfPrfSpec).Domain → Bool :=
  ![fun q => q.isRight, fun q => q.isLeft]

theorem pqChalAnsBudget_eq_kemCca :
    pqChalAnsBudget (X := kemCcaSpec) = ansBudgetSum primAnsBudget kemCcaAnsBudget := by
  funext q
  rcases q with q | q <;>
    simp [pqChalAnsBudget, ansBudgetSum, pqPrimAnsBudget_eq_primAnsBudget, kemCcaAnsBudget]

theorem pqChalAnsBudget_eq_hkdfPrf :
    pqChalAnsBudget (X := hkdfPrfSpec) = ansBudgetSum primAnsBudget hkdfPrfAnsBudget := by
  funext q
  rcases q with q | q <;>
    simp [pqChalAnsBudget, ansBudgetSum, pqPrimAnsBudget_eq_primAnsBudget, hkdfPrfAnsBudget]

theorem shortAnsNonemptyAt_kemCcaSpec :
    ShortAnsNonemptyAt kemCcaSpec kemCcaAnsBudget := fun q => by
  refine ⟨none, (shortAnsAt_sigmaCodec_iff kemCcaSpec kemCcaAnsBudget q none).2 ?_⟩
  change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
  decide

theorem shortAnsNonemptyAt_hkdfPrfSpec :
    ShortAnsNonemptyAt hkdfPrfSpec hkdfPrfAnsBudget := fun q => by
  refine ⟨⟨[], [], []⟩, (shortAnsAt_sigmaCodec_iff hkdfPrfSpec hkdfPrfAnsBudget q ⟨[], [], []⟩).2 ?_⟩
  change (BitCodec.encode (⟨[], [], []⟩ : DRKey)).length ≤ 2 ^ 17
  decide

theorem le_inSecKemIndCca {P : Primitives} {w T D q_dec q_prim : ℕ} {A : KemIndCcaAdv}
    (hB : A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim)
    (hR : KemIndCcaNativeRAMWithin w T D A) :
    KemIndCca P A ≤ InSecKemIndCca P w T D q_dec q_prim :=
  le_iSup_of_le A <| le_iSup_of_le hB <| le_iSup_of_le hR le_rfl

theorem le_inSecHkdfPrf {P : Primitives} {w T D q_prf q_prim : ℕ} {A : HkdfPrfAdv}
    (hB : A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim)
    (hR : HkdfPrfNativeRAMWithin w T D A) :
    HkdfPrf P A ≤ InSecHkdfPrf P w T D q_prf q_prim :=
  le_iSup_of_le A <| le_iSup_of_le hB <| le_iSup_of_le hR le_rfl

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire
